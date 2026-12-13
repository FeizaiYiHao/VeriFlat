use vstd::prelude::*;
use crate::*;

verus! {
/// The live process running on `cpu_id` takes `delta` 4K quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(ctn_ptr);
    let process = old_u.process_map.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.owning_container == ctn_ptr
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& !container.killed
    &&& !container.zombie
    &&& container.quota_4k >= delta
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { quota_4k: (container.quota_4k as int - delta) as usize, ..container }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 4K quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let process = old_u.process_map.spec_index(prc_ptr);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.current_thread == Some(thrd_ptr)
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_4k >= delta
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int - delta) as usize, ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live process running on `cpu_id` takes `delta` 2M quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(ctn_ptr);
    let process = old_u.process_map.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.owning_container == ctn_ptr
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& !container.killed
    &&& !container.zombie
    &&& container.quota_2m >= delta
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { quota_2m: (container.quota_2m as int - delta) as usize, ..container }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 2M quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let process = old_u.process_map.spec_index(prc_ptr);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.current_thread == Some(thrd_ptr)
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_2m >= delta
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int - delta) as usize, ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_2m: (thread.quota_2m as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live process running on `cpu_id` takes `delta` 1G quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(ctn_ptr);
    let process = old_u.process_map.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.owning_container == ctn_ptr
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& !container.killed
    &&& !container.zombie
    &&& container.quota_1g >= delta
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { quota_1g: (container.quota_1g as int - delta) as usize, ..container }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 1G quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let process = old_u.process_map.spec_index(prc_ptr);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process == Some(prc_ptr)
    &&& cpu.current_thread == Some(thrd_ptr)
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.quota_1g >= delta
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int - delta) as usize, ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_1g: (thread.quota_1g as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live head `next_thrd_ptr` of shard `cpu_id` starts running on the non-Off cpu `cpu_id`; the live thread the cpu ran, if
/// any, is requeued at the tail of that shard; a flushed PCID is the next thread's process's, flushed only when that process is
/// not the one running on `cpu_id`.
#[verifier::opaque]
pub open spec fn kernel_u_context_switch_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, next_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(cpu.owning_container);
    let next = old_u.thread_map.spec_index(next_thrd_ptr);
    let requeued = match cpu.current_thread {
        Some(prev_thrd_ptr) => old_u.thread_map.insert(prev_thrd_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..old_u.thread_map.spec_index(prev_thrd_ptr)
        }),
        None => old_u.thread_map,
    };
    let run_queue = container.scheduler.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& !(cpu.state is Off)
    &&& old_u.container_map.dom().contains(cpu.owning_container)
    &&& run_queue.len() > 0
    &&& run_queue.spec_index(0) == next_thrd_ptr
    &&& old_u.thread_map.dom().contains(next_thrd_ptr)
    &&& !next.killed
    &&& next.state is SCHEDULED
    &&& next.owning_container == cpu.owning_container
    &&& old_u.process_map.dom().contains(next.owning_proc)
    &&& cpu.current_thread != Some(next_thrd_ptr)
    &&& cpu.current_process is Some == cpu.current_thread is Some
    &&& (cpu.current_thread is Some ==> {
        let prev = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
        &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
        &&& !prev.killed
        &&& prev.state == (ThreadState::RUNNING { cpu_id })
        &&& prev.owning_proc == cpu.current_process->Some_0
        &&& old_u.process_map.dom().contains(cpu.current_process->Some_0)
        &&& !old_u.process_map.spec_index(cpu.current_process->Some_0).killed
    })
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU {
            state: CpuState::Running, op: CpuOpState::Trap, current_process: Some(next.owning_proc), current_thread: Some(next_thrd_ptr), ..cpu
        }),
        container_map: old_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, match cpu.current_thread { Some(prev_thrd_ptr) => run_queue.skip(1).push(prev_thrd_ptr), None => run_queue.skip(1) }),
            ..container
        }),
        thread_map: requeued.insert(next_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, error_code: None, ..next }),
        cpu_tlb: match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        },
        ..old_u
    })
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.process_map.spec_index(next.owning_proc).pcid && cpu.current_process != Some(next.owning_proc)
}

/// The Idle cpu `cpu_id`, whose own shard is empty, takes the live head `thrd_ptr` of shard `victim_cpu_id`, the lowest
/// other nonempty shard of its container's scheduler, onto shard `cpu_id`.
#[verifier::opaque]
pub open spec fn kernel_u_rebalance_pull_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(cpu.owning_container);
    let queues = container.scheduler;
    let victim_queue = queues.spec_index(victim_cpu_id as int);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& cpu.state is Idle
    &&& old_u.container_map.dom().contains(cpu.owning_container)
    &&& queues.spec_index(cpu_id as int).len() == 0
    &&& first_nonempty_shard(queues, 0, cpu_id) == Some(victim_cpu_id)
    &&& victim_queue.len() > 0
    &&& victim_queue.spec_index(0) == thrd_ptr
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_container == cpu.owning_container
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: queues.update(victim_cpu_id as int, victim_queue.skip(1)).update(cpu_id as int, queues.spec_index(cpu_id as int).push(thrd_ptr)),
            ..container
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..thread }),
        ..old_u
    })
}

/// Cpu `cpu_id` serves container `ctn_ptr`: it is owned by `ctn_ptr` and not Off.
pub open spec fn cpu_serves_container(u: KernelU, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId) -> bool {
    index_valid(NUM_CPUS, cpu_id) && u.cpu_array.spec_index(cpu_id as int).owning_container == ctn_ptr && !(u.cpu_array.spec_index(cpu_id as int).state is Off)
}

/// The lowest index at or above `from`, other than `cpu_id`, whose cpu does not serve `ctn_ptr`.
pub open spec fn first_orphan_shard(u: KernelU, ctn_ptr: RwLockContainerPtr, from: int, cpu_id: CpuId) -> Option<CpuId>
    decreases NUM_CPUS - from,
{
    if from < 0 || from >= NUM_CPUS { None }
    else if from != cpu_id as int && !cpu_serves_container(u, ctn_ptr, from as CpuId) { Some(from as CpuId) }
    else { first_orphan_shard(u, ctn_ptr, from + 1, cpu_id) }
}

/// The first orphan shard of `ctn_ptr` at or after `cursor`, wrapping around to shard 0, other than `cpu_id`.
pub open spec fn orphan_victim(u: KernelU, ctn_ptr: RwLockContainerPtr, cursor: CpuId, cpu_id: CpuId) -> Option<CpuId> {
    match first_orphan_shard(u, ctn_ptr, cursor as int, cpu_id) { Some(victim) => Some(victim), None => first_orphan_shard(u, ctn_ptr, 0, cpu_id) }
}

/// The non-Off cpu `cpu_id` takes the live head `thrd_ptr` of shard `victim_cpu_id`, whose cpu does not serve the cpu's
/// container, onto the tail of shard `cpu_id`.
#[verifier::opaque]
pub open spec fn kernel_u_rebalance_orphan_pull_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(cpu.owning_container);
    let queues = container.scheduler;
    let victim_queue = queues.spec_index(victim_cpu_id as int);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& !(cpu.state is Off)
    &&& old_u.container_map.dom().contains(cpu.owning_container)
    &&& !cpu_serves_container(old_u, cpu.owning_container, victim_cpu_id)
    &&& victim_queue.len() > 0
    &&& victim_queue.spec_index(0) == thrd_ptr
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_container == cpu.owning_container
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: queues.update(victim_cpu_id as int, victim_queue.skip(1)).update(cpu_id as int, queues.spec_index(cpu_id as int).push(thrd_ptr)),
            ..container
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..thread }),
        ..old_u
    })
}

/// The live thread running on `cpu_id` blocks on the live endpoint at `edp_idx` and the CPU goes idle.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_block_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool,
) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thread == Some(thrd_ptr)
    &&& cpu.current_process == Some(thread.owning_proc)
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& thread.endpoint_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..cpu }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            state: waiting_state, blocking_endpoint_ptr: Some(edp_ptr), ipc_payload: payload, ..thread
        }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU {
            queue: endpoint.queue.push(thrd_ptr),
            queue_state: if endpoint.queue.len() == 0 {
                match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
            } else { endpoint.queue_state },
            ..endpoint
        }),
        cpu_tlb: if flushed_default_pcid {
            old_u.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old_u.cpu_tlb },
        ..old_u
    })
}

/// The live caller running on `cpu_id` hands its CPU to the live receive-call head `callee_thrd_ptr` of the
/// endpoint at `edp_idx`, which records the caller and runs; the caller waits for the reply. A flushed PCID is the
/// callee's process's, flushed only when that process is not the caller's.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_call_handoff_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_thrd_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thread == Some(caller_thrd_ptr)
    &&& cpu.current_process == Some(caller_thread.owning_proc)
    &&& old_u.process_map.dom().contains(caller_thread.owning_proc)
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.killed
    &&& caller_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& caller_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& caller_thread.endpoint_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(caller_thrd_ptr)
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == callee_thrd_ptr
    &&& endpoint.queue_state is RECEIVE
    &&& callee_thrd_ptr != caller_thrd_ptr
    &&& old_u.thread_map.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.killed
    &&& callee_thread.state is RECEIVING_CALL
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& callee_thread.blocking_endpoint_ptr == Some(edp_ptr)
    &&& callee_thread.owning_container == caller_thread.owning_container
    &&& old_u.process_map.dom().contains(callee_thread.owning_proc)
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { current_process: Some(callee_thread.owning_proc), current_thread: Some(callee_thrd_ptr), ..cpu }),
        thread_map: old_u.thread_map.insert(caller_thrd_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_thrd_ptr), ..caller_thread })
            .insert(callee_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_thrd_ptr), last_cpu: cpu_id, blocking_endpoint_ptr: None, ..callee_thread }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        cpu_tlb: match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        },
        ..old_u
    })
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.process_map.spec_index(callee_thread.owning_proc).pcid && cpu.current_process != Some(callee_thread.owning_proc)
}

/// The live receive-call thread running on `cpu_id` accepts the live calling head `caller_thrd_ptr` of the endpoint
/// at `edp_idx`: the caller is dequeued and waits for the reply, and the callee records it.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_accept_call_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr,
) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thread == Some(callee_thrd_ptr)
    &&& cpu.current_process == Some(callee_thread.owning_proc)
    &&& old_u.process_map.dom().contains(callee_thread.owning_proc)
    &&& old_u.thread_map.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.killed
    &&& callee_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee_thread.endpoint_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(callee_thrd_ptr)
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == caller_thrd_ptr
    &&& endpoint.queue_state is SEND
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.killed
    &&& caller_thread.state is CALLING
    &&& caller_thread.callee is None
    &&& caller_thread.blocking_endpoint_ptr == Some(edp_ptr)
    &&& caller_thread.owning_container == callee_thread.owning_container
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(callee_thrd_ptr, ThreadU { caller: Some(caller_thrd_ptr), ..callee_thread })
            .insert(caller_thrd_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt: caller_thread.state->CALLING_in_interrupt }, callee: Some(callee_thrd_ptr), blocking_endpoint_ptr: None, ..caller_thread }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        ..old_u
    })
}

/// The live callee running on `cpu_id` replies to its recorded caller `caller_thrd_ptr`, which resumes on `cpu_id`,
/// and waits for the next call on the endpoint at `edp_idx`. A flushed PCID is the caller's process's, flushed only when
/// that process is not the callee's.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_reply_handoff_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thread == Some(callee_thrd_ptr)
    &&& cpu.current_process == Some(callee_thread.owning_proc)
    &&& old_u.process_map.dom().contains(callee_thread.owning_proc)
    &&& old_u.thread_map.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.killed
    &&& callee_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& callee_thread.caller == Some(caller_thrd_ptr)
    &&& callee_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee_thread.endpoint_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(callee_thrd_ptr)
    &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.killed
    &&& caller_thread.state is WAITING_REPLY
    &&& caller_thread.callee == Some(callee_thrd_ptr)
    &&& caller_thread.owning_container == callee_thread.owning_container
    &&& old_u.process_map.dom().contains(caller_thread.owning_proc)
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { current_process: Some(caller_thread.owning_proc), current_thread: Some(caller_thrd_ptr), ..cpu }),
        thread_map: old_u.thread_map.insert(callee_thrd_ptr, ThreadU {
            state: ThreadState::RECEIVING_CALL, caller: None, blocking_endpoint_ptr: Some(edp_ptr), ipc_payload: IpcPayload::Empty, ..callee_thread
        }).insert(caller_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, ..caller_thread }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU {
            queue: endpoint.queue.push(callee_thrd_ptr), queue_state: if endpoint.queue.len() == 0 { EndpointState::RECEIVE } else { endpoint.queue_state }, ..endpoint
        }),
        cpu_tlb: match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        },
        ..old_u
    })
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.process_map.spec_index(caller_thread.owning_proc).pcid && cpu.current_process != Some(caller_thread.owning_proc)
}

/// The live head of the endpoint, waiting in the direction opposite to the live thread running on `cpu_id`, is dequeued and
/// scheduled with `peer_result`: on shard `cpu_id` when it is in the running thread's container, else on its own `last_cpu` shard;
/// an Off CPU may move to the receiver's container, and a PCI function without BAR mappings may move, detached, from the sender
/// process's page table to the receiver process's page table. Detaching an attached function empties the sender table's
/// old DID domain, and the sender table's DID follows `pci_handoff_new_table_did_valid`.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_rendezvous_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>,
) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let peer_thread = old_u.thread_map.spec_index(peer_thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    let container = old_u.container_map.spec_index(peer_thread.owning_container);
    let wake_cpu_id = if peer_thread.owning_container == thread.owning_container { cpu_id } else { peer_thread.last_cpu };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thread == Some(thrd_ptr)
    &&& cpu.current_process == Some(thread.owning_proc)
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !thread.killed
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& thread.endpoint_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == peer_thrd_ptr
    &&& (endpoint.queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
    &&& old_u.thread_map.dom().contains(peer_thrd_ptr)
    &&& peer_thrd_ptr != thrd_ptr
    &&& !peer_thread.killed
    &&& peer_thread.state.is_endpoint_waiting()
    &&& peer_thread.blocking_endpoint_ptr == Some(edp_ptr)
    &&& old_u.container_map.dom().contains(peer_thread.owning_container)
    &&& (cpu_transfer is Some ==> index_valid(NUM_CPUS, cpu_transfer->Some_0.0) && old_u.thread_map.dom().contains(cpu_transfer->Some_0.1))
    &&& pci_transfer matches Some((bdf, sender_prc_ptr, receiver_prc_ptr)) ==> {
        &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
        &&& old_u.process_map.dom().contains(sender_prc_ptr)
        &&& old_u.process_map.dom().contains(receiver_prc_ptr)
        &&& sender_prc_ptr != receiver_prc_ptr
        &&& old_u.process_map.spec_index(sender_prc_ptr).pagetable is Some
        &&& old_u.process_map.spec_index(receiver_prc_ptr).pagetable is Some
        &&& old_u.process_map.spec_index(sender_prc_ptr).iommu_table matches Some(it) ==> pci_handoff_new_table_did_valid(old_u.iommu_root_table.owners, old_u.iommu_root_table.attached,
            sender_prc_ptr, bdf, it.did, new_u.process_map.spec_index(sender_prc_ptr).iommu_table->Some_0.did)
    }
    &&& new_u == (KernelU {
        cpu_array: match cpu_transfer {
            Some((transfer_cpu_id, receiver_thrd_ptr)) => old_u.cpu_array.update(transfer_cpu_id as int, CpuU {
                owning_container: old_u.thread_map.spec_index(receiver_thrd_ptr).owning_container, ..old_u.cpu_array.spec_index(transfer_cpu_id as int)
            }),
            None => old_u.cpu_array,
        },
        container_map: old_u.container_map.insert(peer_thread.owning_container, ContainerU {
            scheduler: container.scheduler.update(wake_cpu_id as int, container.scheduler.spec_index(wake_cpu_id as int).push(peer_thrd_ptr)), ..container
        }),
        thread_map: old_u.thread_map.insert(peer_thrd_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(peer_result), ..peer_thread
        }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        process_map: match pci_transfer {
            Some((bdf, sender_prc_ptr, receiver_prc_ptr)) => {
                let sender_process = old_u.process_map.spec_index(sender_prc_ptr);
                let receiver_process = old_u.process_map.spec_index(receiver_prc_ptr);
                let sender_pagetable = sender_process.pagetable->Some_0;
                let receiver_pagetable = receiver_process.pagetable->Some_0;
                let sender_iommu_table = match sender_process.iommu_table { Some(iommu_table) => Some(PageTableU { did: new_u.process_map.spec_index(sender_prc_ptr).iommu_table->Some_0.did, ..iommu_table }), None => None };
                old_u.process_map.insert(sender_prc_ptr, ProcessU { iommu_table: sender_iommu_table, pagetable: Some(PageTableU { pci_functions: sender_pagetable.pci_functions.remove(bdf), ..sender_pagetable }), ..sender_process })
                    .insert(receiver_prc_ptr, ProcessU { pagetable: Some(PageTableU { pci_functions: receiver_pagetable.pci_functions.insert(bdf, 0), ..receiver_pagetable }), ..receiver_process })
            },
            None => old_u.process_map,
        },
        iommu_root_table: match pci_transfer {
            Some((bdf, _, receiver_prc_ptr)) => IommuRootTableU {
                owners: per_bdf_update(old_u.iommu_root_table.owners, bdf.0 as int, bdf.1 as int, bdf.2 as int, Some(receiver_prc_ptr)),
                attached: per_bdf_update(old_u.iommu_root_table.attached, bdf.0 as int, bdf.1 as int, bdf.2 as int, false),
            },
            None => old_u.iommu_root_table,
        },
        iommu_tlb: match pci_transfer {
            Some((bdf, sender_prc_ptr, _)) => {
                let old_did = match old_u.process_map.spec_index(sender_prc_ptr).iommu_table { Some(iommu_table) => iommu_table.did, None => None };
                if old_u.iommu_root_table.attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did is Some {
                    old_u.iommu_tlb.insert(old_did->Some_0, new_u.iommu_tlb.spec_index(old_did->Some_0))
                } else { old_u.iommu_tlb }
            },
            None => old_u.iommu_tlb,
        },
        ..old_u
    })
    &&& pci_transfer matches Some((bdf, sender_prc_ptr, _)) ==> {
        let old_did = match old_u.process_map.spec_index(sender_prc_ptr).iommu_table { Some(iommu_table) => iommu_table.did, None => None };
        old_u.iommu_root_table.attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did is Some
            ==> iommu_tlb_subset_of_cacheable_u(new_u, old_did->Some_0, new_u.iommu_tlb.spec_index(old_did->Some_0))
    }
}

/// The running thread's result of meeting the queue head of the endpoint at `edp_idx`, decided from the two
/// payloads as the implementation does. Empty payloads in opposite directions succeed. A CPU handover needs
/// different containers and an Off CPU of the sender's container; an endpoint transfer needs the sender's
/// source descriptor and a free receiver target descriptor; a pages transfer needs equal lengths and different
/// processes; a PCI handover needs the same function named on both sides, different processes, a sender process
/// whose page table holds the function with no BAR mapping, and a receiver process whose page table holds fewer than
/// `PCI_FUNCTIONS_PER_PROCESS` functions. Any other pairing is a type mismatch. Success on Endpoint and Pages
/// payloads starts their multi-step transfer. A running thread that calls or receives a call gets only an error here:
/// `ErrorCallAcrossContainers` when the head waits in the matching call state, else a type mismatch.
pub open spec fn ipc_rendezvous_result(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload) -> RetValueType {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let peer_thread = old_u.thread_map.spec_index(old_u.endpoint_map.spec_index(thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0));
    let sends = waiting_state.is_endpoint_send_waiting();
    let sender_thread = if sends { thread } else { peer_thread };
    let receiver_thread = if sends { peer_thread } else { thread };
    let sent = if sends { payload } else { peer_thread.ipc_payload };
    let received = if sends { peer_thread.ipc_payload } else { payload };
    if waiting_state is CALLING || waiting_state is RECEIVING_CALL {
        if (if sends { peer_thread.state is RECEIVING_CALL } else { peer_thread.state is CALLING }) { RetValueType::ErrorCallAcrossContainers } else { RetValueType::ErrorIpcTypeMismatch }
    } else if peer_thread.state != (if sends { ThreadState::RECEIVING } else { ThreadState::SENDING }) { RetValueType::ErrorIpcTypeMismatch } else {
        match (sent, received) {
            (IpcPayload::Empty, IpcPayload::Empty) => RetValueType::Success,
            (IpcPayload::Cpu { cpu_id: transfer_cpu_id }, IpcPayload::ReceiveCpu) => {
                let cpu = old_u.cpu_array.spec_index(transfer_cpu_id as int);
                if sender_thread.owning_container == receiver_thread.owning_container { RetValueType::ErrorIpcSameContainer }
                else if !index_valid(NUM_CPUS, transfer_cpu_id) || cpu.owning_container != sender_thread.owning_container { RetValueType::ErrorIpcCpuOwnerMismatch }
                else if !(cpu.state is Off) { RetValueType::ErrorIpcCpuNotOff }
                else if sends { RetValueType::Success } else { RetValueType::SuccessUsize { value: transfer_cpu_id } }
            },
            (IpcPayload::Endpoint { endpoint_index: source_edp_idx }, IpcPayload::Endpoint { endpoint_index: target_edp_idx }) => {
                if sender_thread.endpoint_descriptors.spec_index(source_edp_idx as int) is None { RetValueType::ErrorIpcEndpointSourceInvalid }
                else if receiver_thread.endpoint_descriptors.spec_index(target_edp_idx as int) is Some { RetValueType::ErrorIpcEndpointTargetInUse }
                else { RetValueType::Success }
            },
            (IpcPayload::Pages { va_range: source_range }, IpcPayload::Pages { va_range: target_range }) => {
                if source_range.len != target_range.len { RetValueType::ErrorIpcTypeMismatch }
                else if sender_thread.owning_proc == receiver_thread.owning_proc { RetValueType::ErrorIpcSameProcess }
                else { RetValueType::Success }
            },
            (IpcPayload::Pci { bus: sent_bus, dev: sent_dev, fun: sent_fun }, IpcPayload::Pci { bus: received_bus, dev: received_dev, fun: received_fun }) => {
                if sent_bus != received_bus || sent_dev != received_dev || sent_fun != received_fun { RetValueType::ErrorIpcTypeMismatch }
                else if sender_thread.owning_proc == receiver_thread.owning_proc { RetValueType::ErrorIpcSameProcess }
                else {
                    let bdf = (sent_bus as usize, sent_dev as usize, sent_fun as usize);
                    let sender_functions = old_u.process_map.spec_index(sender_thread.owning_proc).pagetable->Some_0.pci_functions;
                    if !sender_functions.dom().contains(bdf) { RetValueType::ErrorIpcPciOwnerMismatch }
                    else if sender_functions.spec_index(bdf) != 0 { RetValueType::ErrorIpcPciBarMapped }
                    else if old_u.process_map.spec_index(receiver_thread.owning_proc).pagetable->Some_0.pci_functions.dom().len() >= PCI_FUNCTIONS_PER_PROCESS { RetValueType::ErrorIpcPciReceiverFull }
                    else { RetValueType::Success }
                }
            },
            _ => RetValueType::ErrorIpcTypeMismatch,
        }
    }
}

/// Exactly one TLB entry changes, that of a valid cpu for `pcid`, owned by the container `ctn_ptr` when it is given, and it keeps
/// only what that cpu may cache under `pcid`. Nothing else changes.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_tlb_pcid_flushed(old_u: KernelU, new_u: KernelU, pcid: Pcid, ctn_ptr: Option<RwLockContainerPtr>) -> bool {
    let changed = new_u.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !old_u.cpu_tlb.dom().contains(key) || old_u.cpu_tlb.spec_index(key) != new_u.cpu_tlb.spec_index(key));
    &&& old_u.cpu_tlb.dom().subset_of(new_u.cpu_tlb.dom())
    &&& changed.len() == 1
    &&& forall|key: (CpuId, Pcid)| #![trigger changed.contains(key)] changed.contains(key) ==> {
        &&& index_valid(NUM_CPUS, key.0)
        &&& key.1 == pcid
        &&& ctn_ptr is Some ==> old_u.cpu_array.spec_index(key.0 as int).owning_container == ctn_ptr->Some_0
        &&& cpu_tlb_subset_of_cacheable_u(new_u, key.0, pcid, new_u.cpu_tlb.spec_index(key))
    }
    &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..old_u })
}

/// CPU `cpu_id`, owned by the container `ctn_ptr`, runs INVPCID individual-address invalidations under `pcid` of the `len`
/// addresses, 4K or 2M apart by `stride_2m`, from `start_va`: they drop the translations of those addresses, the walker may refill
/// present ones at once, and every other translation of `(cpu_id, pcid)` stays. Nothing else changes.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_tlb_va_flushed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, ctn_ptr: RwLockContainerPtr) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_array.spec_index(cpu_id as int).owning_container == ctn_ptr
    &&& pcid_valid(pcid)
    &&& pcid != KERNEL_DEFAULT_PCID
    &&& new_u.cpu_tlb == old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& cpu_tlb_va_range_flushed_u(new_u, cpu_id, pcid, start_va, len, stride_2m, old_u.cpu_tlb.spec_index((cpu_id, pcid)), new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..old_u })
}

/// Only `process` changes: its quota of `size` increases and every other field stays.
#[verifier::opaque]
pub open spec fn kernel_u_process_quota_increased(pre: KernelU, post: KernelU, process: RwLockProcessPtr, size: PageSize) -> bool {
    let before = pre.process_map[process];
    let after = post.process_map[process];
    &&& pre.process_map.dom().contains(process)
    &&& match size {
        PageSize::SZ4k => after.quota_4k > before.quota_4k && after == (ProcessU { quota_4k: after.quota_4k, ..before }),
        PageSize::SZ2m => after.quota_2m > before.quota_2m && after == (ProcessU { quota_2m: after.quota_2m, ..before }),
        PageSize::SZ1g => after.quota_1g > before.quota_1g && after == (ProcessU { quota_1g: after.quota_1g, ..before }),
    }
    &&& post == (KernelU { process_map: pre.process_map.insert(process, after), ..pre })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 4K quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_4k_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.container_map.dom().filter(|c: RwLockContainerPtr| old_u.container_map.spec_index(c) != new_u.container_map.spec_index(c));
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u.container_map != old_u.container_map
    &&& new_u.container_map.dom() == old_u.container_map.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.container_map.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.container_map.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.container_map.spec_index(c).quota_4k > old_u.container_map.spec_index(c).quota_4k
        &&& new_u.container_map.spec_index(c) == (ContainerU { quota_4k: new_u.container_map.spec_index(c).quota_4k, ..old_u.container_map.spec_index(c) })
    }
    &&& new_u == (KernelU { container_map: new_u.container_map, ..old_u })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 2M quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_2m_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.container_map.dom().filter(|c: RwLockContainerPtr| old_u.container_map.spec_index(c) != new_u.container_map.spec_index(c));
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u.container_map != old_u.container_map
    &&& new_u.container_map.dom() == old_u.container_map.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.container_map.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.container_map.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.container_map.spec_index(c).quota_2m > old_u.container_map.spec_index(c).quota_2m
        &&& new_u.container_map.spec_index(c) == (ContainerU { quota_2m: new_u.container_map.spec_index(c).quota_2m, ..old_u.container_map.spec_index(c) })
    }
    &&& new_u == (KernelU { container_map: new_u.container_map, ..old_u })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 1G quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_1g_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.container_map.dom().filter(|c: RwLockContainerPtr| old_u.container_map.spec_index(c) != new_u.container_map.spec_index(c));
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u.container_map != old_u.container_map
    &&& new_u.container_map.dom() == old_u.container_map.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.container_map.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.container_map.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.container_map.spec_index(c).quota_1g > old_u.container_map.spec_index(c).quota_1g
        &&& new_u.container_map.spec_index(c) == (ContainerU { quota_1g: new_u.container_map.spec_index(c).quota_1g, ..old_u.container_map.spec_index(c) })
    }
    &&& new_u == (KernelU { container_map: new_u.container_map, ..old_u })
}

#[verifier::opaque]
pub open spec fn kernel_u_container_root_published(
    old_u: KernelU, new_u: KernelU, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, transfer_cpu_id: CpuId, funding: usize, process_quota: usize,
    moved: Set<PagePtr>, thread_pg_ptr: PagePtr, progress: Option<SyscallProgress>, thread_id: LockThreadId,
) -> bool {
    let actual_moved = old_u.container_map.spec_index(parent_ctn_ptr).owned_pages.difference(new_u.container_map.spec_index(parent_ctn_ptr).owned_pages);
    let ancestors = old_u.container_map.spec_index(parent_ctn_ptr).uppertree_seq.push(parent_ctn_ptr);
    &&& old_u.container_map.dom().contains(parent_ctn_ptr)
    &&& !old_u.container_map.dom().contains(child_ctn_ptr)
    &&& !old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& funding >= process_quota
    &&& old_u.thread_map.spec_index(thrd_ptr).quota_4k >= 8 + funding
    &&& old_u.thread_map.spec_index(thrd_ptr).quota_2m >= 2
    &&& old_u.cpu_array.spec_index(transfer_cpu_id as int).state is Off
    &&& old_u.cpu_array.spec_index(transfer_cpu_id as int).owning_container == parent_ctn_ptr
    &&& new_u.container_map.dom() == old_u.container_map.dom().insert(child_ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.container_map.spec_index(c)] old_u.container_map.dom().contains(c) ==> new_u.container_map.spec_index(c) == (ContainerU {
            children: if c == parent_ctn_ptr { old_u.container_map.spec_index(c).children.push(child_ctn_ptr) } else { old_u.container_map.spec_index(c).children },
            subtree_set: if ancestors.contains(c) { old_u.container_map.spec_index(c).subtree_set.insert(child_ctn_ptr) } else { old_u.container_map.spec_index(c).subtree_set },
            owned_pages: if c == parent_ctn_ptr { new_u.container_map.spec_index(parent_ctn_ptr).owned_pages } else { old_u.container_map.spec_index(c).owned_pages },
            ..old_u.container_map.spec_index(c)
        })
    &&& new_u.container_map.spec_index(parent_ctn_ptr).owned_pages.subset_of(old_u.container_map.spec_index(parent_ctn_ptr).owned_pages)
    &&& actual_moved == moved
    &&& !moved.contains(thread_pg_ptr)
    &&& new_u.container_map.spec_index(parent_ctn_ptr).owned_pages.contains(thread_pg_ptr)
    &&& moved.contains(child_ctn_ptr) && moved.contains(prc_ptr) && moved.contains(new_u.container_map.spec_index(child_ctn_ptr).cpu_set)
    &&& new_u.container_map.spec_index(child_ctn_ptr) == (ContainerU {
        lock_state: LockStateU::WriteLocked { writer: thread_id }, lock_process_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
        root_process: prc_ptr, owned_processes: set![prc_ptr], owned_threads: Set::empty(), owned_endpoints: Set::empty(), owned_pages: moved,
        parent: Some(parent_ctn_ptr), depth: (old_u.container_map.spec_index(parent_ctn_ptr).depth + 1) as usize, scheduler: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        cpu_set: new_u.container_map.spec_index(child_ctn_ptr).cpu_set, cpu_set_lock: LockStateU::WriteLocked { writer: thread_id },
        cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: pcid_initial_free_stack(),
        quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, killed: false, cpu_set_killed: false,
    })
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: thread_id }, ..old_u.cpu_array.spec_index(transfer_cpu_id as int) }),
        container_map: new_u.container_map,
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: thread_id }, zombie: false,
            pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: thread_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pagetable_window_locks: Map::empty(), pci_functions: Map::empty() }),
            iommu_table: None, pcid: 1usize, owning_container: child_ctn_ptr, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            quota_4k: (old_u.thread_map.spec_index(thrd_ptr).quota_4k - 8 - funding) as usize, quota_2m: (old_u.thread_map.spec_index(thrd_ptr).quota_2m - 2) as usize,
            syscall_progress: progress, ..old_u.thread_map.spec_index(thrd_ptr)
        }),
        ..old_u
    })
}

#[verifier::opaque]
pub open spec fn kernel_u_cpu_and_page_owner_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source_ctn_ptr: RwLockContainerPtr, target_ctn_ptr: RwLockContainerPtr, pg_ptr: PagePtr) -> bool {
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, owning_container: target_ctn_ptr, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        container_map: old_u.container_map.insert(source_ctn_ptr, ContainerU {
            cpu_set_lock: LockStateU::Unlocked, owned_pages: old_u.container_map.spec_index(source_ctn_ptr).owned_pages.remove(pg_ptr), ..old_u.container_map.spec_index(source_ctn_ptr)
        }).insert(target_ctn_ptr, ContainerU { cpu_set_lock: LockStateU::Unlocked, owned_pages: old_u.container_map.spec_index(target_ctn_ptr).owned_pages.insert(pg_ptr), ..old_u.container_map.spec_index(target_ctn_ptr) }),
        ..old_u
    })
}

/// Thread `thrd_ptr` pays 8 + `funding` 4K quota and two 2M quota for the new child container `child_ctn_ptr` of `parent_ctn_ptr`
/// and its root process `prc_ptr`, which has an empty page table, PCID 1 and no IOMMU table; the child container, the process and
/// its page table are write-locked by `thread_id`. `2 * 512 + 9 + funding` pages, among them the child container's, the process's
/// and the child's cpu set page, move from the parent's owned pages to the child; the child keeps `funding - process_quota` 4K quota
/// and the process `process_quota`; the Off cpu `transfer_cpu_id` of the parent moves to the child; the parent's cpu set is
/// unlocked; and the thread's progress becomes `progress`.
#[verifier::opaque]
pub open spec fn kernel_u_container_root_created(
    old_u: KernelU, new_u: KernelU, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, transfer_cpu_id: CpuId, funding: usize, process_quota: usize, progress: Option<SyscallProgress>, thread_id: LockThreadId,
) -> bool {
    let parent_container = old_u.container_map.spec_index(parent_ctn_ptr);
    let child_container = new_u.container_map.spec_index(child_ctn_ptr);
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let transfer_cpu = old_u.cpu_array.spec_index(transfer_cpu_id as int);
    let moved = parent_container.owned_pages.difference(new_u.container_map.spec_index(parent_ctn_ptr).owned_pages);
    let ancestors = parent_container.uppertree_seq.push(parent_ctn_ptr);
    &&& old_u.container_map.dom().contains(parent_ctn_ptr)
    &&& !old_u.container_map.dom().contains(child_ctn_ptr)
    &&& !old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& funding >= process_quota
    &&& thread.quota_4k >= 8 + funding
    &&& thread.quota_2m >= 2
    &&& transfer_cpu.state is Off
    &&& transfer_cpu.owning_container == parent_ctn_ptr
    &&& new_u.container_map.dom() == old_u.container_map.dom().insert(child_ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.container_map.spec_index(c)] old_u.container_map.dom().contains(c) ==> new_u.container_map.spec_index(c) == (ContainerU {
            children: if c == parent_ctn_ptr { old_u.container_map.spec_index(c).children.push(child_ctn_ptr) } else { old_u.container_map.spec_index(c).children },
            subtree_set: if ancestors.contains(c) { old_u.container_map.spec_index(c).subtree_set.insert(child_ctn_ptr) } else { old_u.container_map.spec_index(c).subtree_set },
            owned_pages: if c == parent_ctn_ptr { new_u.container_map.spec_index(parent_ctn_ptr).owned_pages } else { old_u.container_map.spec_index(c).owned_pages },
            cpu_set_lock: if c == parent_ctn_ptr { LockStateU::Unlocked } else { old_u.container_map.spec_index(c).cpu_set_lock },
            ..old_u.container_map.spec_index(c)
        })
    &&& new_u.container_map.spec_index(parent_ctn_ptr).owned_pages.subset_of(parent_container.owned_pages)
    &&& moved.len() == 2 * 512 + 9 + funding
    &&& moved.contains(child_ctn_ptr) && moved.contains(prc_ptr) && moved.contains(child_container.cpu_set)
    &&& child_container == (ContainerU {
        lock_state: LockStateU::WriteLocked { writer: thread_id }, lock_process_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
        root_process: prc_ptr, owned_processes: set![prc_ptr], owned_threads: Set::empty(), owned_endpoints: Set::empty(), owned_pages: moved,
        parent: Some(parent_ctn_ptr), depth: (parent_container.depth + 1) as usize, scheduler: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        cpu_set: child_container.cpu_set, cpu_set_lock: LockStateU::Unlocked,
        cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: pcid_initial_free_stack(),
        quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, killed: false, cpu_set_killed: false,
    })
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, owning_container: child_ctn_ptr, ..transfer_cpu }),
        container_map: new_u.container_map,
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: thread_id }, zombie: false,
            pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: thread_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pagetable_window_locks: Map::empty(), pci_functions: Map::empty() }),
            iommu_table: None, pcid: 1usize, owning_container: child_ctn_ptr, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            quota_4k: (thread.quota_4k - 8 - funding) as usize, quota_2m: (thread.quota_2m - 2) as usize,
            syscall_progress: progress, ..thread
        }),
        ..old_u
    })
}

/// The objects a share names: the thread whose process is the source, the target process, the
/// thread whose quota pays for target directory pages, the container that owns the target, and the
/// container that hands over directory pages.
pub ghost struct Share4kObjects {
    pub source_thread: RwLockThreadPtr,
    pub target: RwLockProcessPtr,
    pub quota_thread: RwLockThreadPtr,
    pub target_container: RwLockContainerPtr,
    pub transfer_source: Option<RwLockContainerPtr>,
}

/// The objects of the share recorded by the thread running on `cpu_id`: a new process shares into
/// its recorded child, a new container into its recorded child container's root process, and a
/// pages rendezvous from the sender into the receiver, which is the recorded peer exactly when the
/// peer was dequeued into transit while receiving, and a caller share from the running thread into the process of its
/// recorded caller, which pays, inside the running thread's container.
pub open spec fn share_4k_objects(u: KernelU, cpu_id: CpuId) -> Share4kObjects {
    let thrd_ptr = u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = u.thread_map.spec_index(thrd_ptr);
    match thread.syscall_progress->Some_0->Share4k_origin {
        Share4kOrigin::NewProcess(record) => Share4kObjects {
            source_thread: thrd_ptr, target: record.child->Some_0, quota_thread: thrd_ptr, target_container: thread.owning_container, transfer_source: None,
        },
        Share4kOrigin::NewContainer(record) => Share4kObjects {
            source_thread: thrd_ptr, target: u.container_map.spec_index(record.child_container->Some_0).root_process, quota_thread: thrd_ptr,
            target_container: record.child_container->Some_0, transfer_source: Some(thread.owning_container),
        },
        Share4kOrigin::IpcPages { peer: peer_thrd_ptr } => {
            let receiver_thrd_ptr = if u.thread_map.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { peer_thrd_ptr } else { thrd_ptr };
            Share4kObjects {
                source_thread: if u.thread_map.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { thrd_ptr } else { peer_thrd_ptr },
                target: u.thread_map.spec_index(receiver_thrd_ptr).owning_proc, quota_thread: receiver_thrd_ptr,
                target_container: u.thread_map.spec_index(receiver_thrd_ptr).owning_container, transfer_source: None,
            }
        },
        Share4kOrigin::ShareCaller4k => {
            let caller_thrd_ptr = thread.caller->Some_0;
            Share4kObjects {
                source_thread: thrd_ptr, target: u.thread_map.spec_index(caller_thrd_ptr).owning_proc, quota_thread: caller_thrd_ptr,
                target_container: thread.owning_container, transfer_source: None,
            }
        },
    }
}

/// The cpu and its running thread are write-locked while the thread records a share, and so is the peer of a
/// pages rendezvous, which is in transit with the running thread; a caller share names a present recorded caller.
pub open spec fn share_4k_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = u.thread_map.spec_index(thrd_ptr);
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& u.thread_map.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is Share4k
    &&& origin is IpcPages ==> {
        let peer_thrd_ptr = origin->IpcPages_peer;
        let peer_thread = u.thread_map.spec_index(peer_thrd_ptr);
        &&& u.thread_map.dom().contains(peer_thrd_ptr)
        &&& peer_thread.lock_state is WriteLocked
        &&& peer_thread.state is IPC_TRANSIT
        &&& peer_thread.state->IPC_TRANSIT_partner == thrd_ptr
    }
    &&& origin is ShareCaller4k ==> thread.caller is Some && u.thread_map.dom().contains(thread.caller->Some_0)
}

/// `ctn_ptr`, the running thread's container or a direct child of that live, non-zombie container, records an
/// offline request for `target_cpu_id`, a non-Off cpu it owns whose request bit is clear.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_offline_request_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let container = old_u.container_map.spec_index(ctn_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& cpu.owning_container == ctn_ptr || (container.parent == Some(cpu.owning_container) && old_u.container_map.dom().contains(cpu.owning_container)
        && !old_u.container_map.spec_index(cpu.owning_container).killed && !old_u.container_map.spec_index(cpu.owning_container).zombie)
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.cpu_array.spec_index(target_cpu_id as int).owning_container == ctn_ptr
    &&& !(old_u.cpu_array.spec_index(target_cpu_id as int).state is Off)
    &&& container.cpu_offline_requests.len() == NUM_CPUS
    &&& !container.cpu_offline_requests.spec_index(target_cpu_id as int)
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(target_cpu_id as int, true), ..container }),
        ..old_u
    })
}

/// `target_cpu_id`, an Off cpu owned by `ctn_ptr`, the running thread's container or a direct child of that
/// live, non-zombie container, becomes Idle.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_online_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let target_cpu = old_u.cpu_array.spec_index(target_cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& cpu.owning_container == ctn_ptr || (old_u.container_map.spec_index(ctn_ptr).parent == Some(cpu.owning_container) && old_u.container_map.dom().contains(cpu.owning_container)
        && !old_u.container_map.spec_index(cpu.owning_container).killed && !old_u.container_map.spec_index(cpu.owning_container).zombie)
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.cpu_array.len() == NUM_CPUS
    &&& target_cpu.owning_container == ctn_ptr
    &&& target_cpu.state is Off
    &&& new_u == (KernelU { cpu_array: old_u.cpu_array.update(target_cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..target_cpu }), ..old_u })
}

/// The running process, alive, with `(bus, device, function)` in its page table's PCI function array and an IOMMU table,
/// attaches DMA translation to that function. The table keeps its DID, or adopts the function's candidate DID when it has none; nothing
/// else changes.
#[verifier::opaque]
pub open spec fn kernel_u_pci_attach_dma_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_process->Some_0;
    let process = old_u.process_map.spec_index(prc_ptr);
    let attached = old_u.iommu_root_table.attached;
    let iommu_table = process.iommu_table->Some_0;
    let did = match iommu_table.did { Some(did) => did, None => pci_bdf_flat_index(bus, device, function) };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process is Some
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& pci_bdf_valid(bus, device, function)
    &&& process.pagetable is Some
    &&& process.pagetable->Some_0.pci_functions.dom().contains((bus, device, function))
    &&& process.iommu_table is Some
    &&& !attached.spec_index(bus as int).spec_index(device as int).spec_index(function as int)
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { iommu_table: Some(PageTableU { did: Some(did), ..iommu_table }), ..process }),
        iommu_root_table: IommuRootTableU { attached: per_bdf_update(attached, bus as int, device as int, function as int, true), ..old_u.iommu_root_table },
        ..old_u
    })
}

/// The running process, alive and the root process of the root container (it has no parent and its container has none),
/// claims the unowned function `(bus, device, function)` into its page table's PCI function array, which has a free entry:
/// the function becomes owned by the process with no BAR mapping; nothing else changes.
#[verifier::opaque]
pub open spec fn kernel_u_pci_claim_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_process->Some_0;
    let process = old_u.process_map.spec_index(prc_ptr);
    let pagetable = process.pagetable->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_process is Some
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& !process.killed
    &&& process.parent is None
    &&& old_u.container_map.dom().contains(process.owning_container)
    &&& old_u.container_map.spec_index(process.owning_container).parent is None
    &&& pci_bdf_valid(bus, device, function)
    &&& old_u.iommu_root_table.owners.spec_index(bus as int).spec_index(device as int).spec_index(function as int) is None
    &&& process.pagetable is Some
    &&& pagetable.pci_functions.dom().len() < PCI_FUNCTIONS_PER_PROCESS
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { pagetable: Some(PageTableU { pci_functions: pagetable.pci_functions.insert((bus, device, function), 0), ..pagetable }), ..process }),
        iommu_root_table: IommuRootTableU { owners: per_bdf_update(old_u.iommu_root_table.owners, bus as int, device as int, function as int, Some(prc_ptr)), ..old_u.iommu_root_table },
        ..old_u
    })
}

/// The non-Off cpu `cpu_id`, whose container `C` has a pending request for it, goes Off and unlocked: its running
/// thread, if any, is requeued at the tail of shard `cpu_id` of `C`'s scheduler, `C`'s request bit for the cpu is
/// cleared, and the cpu's TLB entries are flushed except an unflushed default-PCID entry.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_went_off(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_default_pcid: bool) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let container = old_u.container_map.spec_index(ctn_ptr);
    let requeued = match cpu.current_thread {
        Some(prev_thrd_ptr) => old_u.thread_map.insert(prev_thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..old_u.thread_map.spec_index(prev_thrd_ptr) }),
        None => old_u.thread_map,
    };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_array.len() == NUM_CPUS
    &&& !(cpu.state is Off)
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& container.cpu_offline_requests.len() == NUM_CPUS
    &&& container.cpu_offline_requests.spec_index(cpu_id as int)
    &&& cpu.current_process is Some == cpu.current_thread is Some
    &&& (cpu.current_thread is Some ==> {
        let prev = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
        &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
        &&& !prev.killed
        &&& prev.state == (ThreadState::RUNNING { cpu_id })
        &&& prev.owning_proc == cpu.current_process->Some_0
        &&& old_u.process_map.dom().contains(cpu.current_process->Some_0)
        &&& !old_u.process_map.spec_index(cpu.current_process->Some_0).killed
    })
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, state: CpuState::Off, op: CpuOpState::Off, current_process: None, current_thread: None, ..cpu }),
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU {
            scheduler: match cpu.current_thread {
                Some(prev_thrd_ptr) => container.scheduler.update(cpu_id as int, container.scheduler.spec_index(cpu_id as int).push(prev_thrd_ptr)),
                None => container.scheduler,
            },
            cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
            ..container
        }),
        thread_map: requeued,
        cpu_tlb: cpu_tlb_after_cpu_went_off(old_u.cpu_tlb, cpu_id, flushed_default_pcid),
        ..old_u
    })
}

/// One 4K quota of `thrd_ptr` funds a new empty, unlocked receive endpoint `edp_ptr` of `ctn_ptr`,
/// installed at the thread's empty descriptor `edp_idx`; the thread's progress is cleared.
#[verifier::opaque]
pub open spec fn kernel_u_new_endpoint_changed(
    old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx, edp_ptr: RwLockEndpointPtr,
) -> bool {
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let container = old_u.container_map.spec_index(ctn_ptr);
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& !old_u.endpoint_map.dom().contains(edp_ptr)
    &&& edp_idx_valid(edp_idx)
    &&& thread.quota_4k > 0
    &&& thread.endpoint_descriptors.spec_index(edp_idx as int) is None
    &&& new_u == (KernelU {
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU {
            lock_state: LockStateU::Unlocked, queue: Seq::empty(), queue_state: EndpointState::RECEIVE, owning_threads: set![(thrd_ptr, edp_idx)],
            owning_container: ctn_ptr, killed: false,
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            quota_4k: (thread.quota_4k as int - 1) as usize, endpoint_descriptors: thread.endpoint_descriptors.update(edp_idx as int, Some(edp_ptr)),
            syscall_progress: None, ..thread
        }),
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { owned_endpoints: container.owned_endpoints.insert(edp_ptr), ..container }),
        ..old_u
    })
}

/// The running thread `thrd_ptr` exits from `cpu_id`, which goes idle. The thread leaves the thread map and its
/// container's thread set; its process drops it and absorbs its quota; a process left without threads becomes a zombie, shows
/// no page table or IOMMU table, and returns its PCID to its container's free set; a zombie root process makes its container a
/// zombie; the container owning the thread's page regains one 4K quota; and at most the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB
/// entry is flushed.
#[verifier::opaque]
pub open spec fn kernel_u_thread_exit_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool) -> bool {
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let prc_ptr = thread.owning_proc;
    let ctn_ptr = thread.owning_container;
    let process = old_u.process_map.spec_index(prc_ptr);
    let threads = process.owned_threads.remove_value(thrd_ptr);
    let zombie = threads.len() == 0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u.container_map.dom() == old_u.container_map.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.container_map.spec_index(c)]
        old_u.container_map.dom().contains(c) ==> {
            let container = old_u.container_map.spec_index(c);
            let quota_4k = if container.owned_pages.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
            new_u.container_map.spec_index(c) == if c == ctn_ptr {
                ContainerU {
                    zombie: container.zombie || (zombie && container.root_process == prc_ptr), owned_threads: container.owned_threads.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(process.pcid) } else { container.free_pcids }, ..container
                }
            } else { ContainerU { quota_4k, ..container } }
        }
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        container_map: new_u.container_map,
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            zombie, pagetable: if zombie { None } else { process.pagetable }, iommu_table: if zombie { None } else { process.iommu_table },
            quota_4k: (process.quota_4k + thread.quota_4k) as usize, quota_2m: (process.quota_2m + thread.quota_2m) as usize,
            quota_1g: (process.quota_1g + thread.quota_1g) as usize, owned_threads: threads, ..process
        }),
        thread_map: old_u.thread_map.remove(thrd_ptr),
        cpu_tlb: if flushed_default_pcid {
            old_u.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old_u.cpu_tlb },
        ..old_u
    })
}

/// One killed dangling thread, write-locked by `thread_id`, linked to no thread, listed by no process, and holding no
/// descriptor, leaves the thread map and its container's thread set, and the container owning its page regains one 4K quota; the kernel chooses the
/// dangling thread.
#[verifier::opaque]
pub open spec fn kernel_u_dangling_thread_reclaimed(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
    &&& new_u.thread_map.dom().subset_of(old_u.thread_map.dom())
    &&& removed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger removed.contains(t)]
        removed.contains(t) ==> {
            let dangling = old_u.thread_map.spec_index(t);
            &&& dangling.state is KILLED
            &&& dangling.lock_state == (LockStateU::WriteLocked { writer: thread_id })
            &&& dangling.caller is None
            &&& dangling.callee is None
            &&& forall|p: RwLockProcessPtr| #![trigger old_u.process_map.spec_index(p).owned_threads.contains(t)] old_u.process_map.dom().contains(p) ==> !old_u.process_map.spec_index(p).owned_threads.contains(t)
            &&& forall|j: int| #![trigger dangling.endpoint_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> dangling.endpoint_descriptors.spec_index(j) is None
            &&& new_u == (KernelU {
                container_map: Map::new(old_u.container_map.dom(), |c: RwLockContainerPtr| {
                    let container = old_u.container_map.spec_index(c);
                    ContainerU {
                        owned_threads: if c == dangling.owning_container { container.owned_threads.remove(t) } else { container.owned_threads },
                        quota_4k: if container.owned_pages.contains(t) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
                    }
                }),
                thread_map: old_u.thread_map.remove(t),
                ..old_u
            })
        }
}

/// A process kill credits the caller for a reclaimed thread page owned by its container.
#[verifier::opaque]
pub open spec fn kernel_u_dangling_thread_reclaimed_to_process(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
    let caller = old_u.cpu_array[cpu_id as int].current_process->Some_0;
    let current_thread = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_array[cpu_id as int].current_process is Some
    &&& old_u.cpu_array[cpu_id as int].current_thread is Some
    &&& old_u.process_map.dom().contains(caller)
    &&& old_u.thread_map.dom().contains(current_thread)
    &&& old_u.thread_map[current_thread].syscall_progress is Some
    &&& old_u.thread_map[current_thread].syscall_progress->Some_0 is KillProcess
    &&& old_u.process_map[caller].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.process_map[caller].quota_4k < usize::MAX
    &&& new_u.thread_map.dom().subset_of(old_u.thread_map.dom())
    &&& removed.len() == 1
    &&& forall|dangling_ptr: RwLockThreadPtr| #![trigger removed.contains(dangling_ptr)]
        removed.contains(dangling_ptr) ==> {
            let dangling = old_u.thread_map.spec_index(dangling_ptr);
            &&& old_u.container_map[old_u.process_map[caller].owning_container].owned_pages.contains(dangling_ptr)
            &&& dangling.state is KILLED
            &&& dangling.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& dangling.caller is None
            &&& dangling.callee is None
            &&& forall|p: RwLockProcessPtr| #![trigger old_u.process_map[p].owned_threads.contains(dangling_ptr)] old_u.process_map.dom().contains(p) ==> !old_u.process_map[p].owned_threads.contains(dangling_ptr)
            &&& forall|j: int| #![trigger dangling.endpoint_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> dangling.endpoint_descriptors[j] is None
            &&& new_u == (KernelU {
                container_map: Map::new(old_u.container_map.dom(), |c: RwLockContainerPtr| {
                    let container = old_u.container_map[c];
                    ContainerU {
                        owned_threads: if c == dangling.owning_container { container.owned_threads.remove(dangling_ptr) } else { container.owned_threads },
                        ..container
                    }
                }),
                process_map: old_u.process_map.insert(caller, ProcessU { quota_4k: (old_u.process_map[caller].quota_4k + 1) as usize, ..old_u.process_map[caller] }),
                thread_map: old_u.thread_map.remove(dangling_ptr),
                ..old_u
            })
        }
}

/// Thread `thrd_ptr` drops the last reference of the unlocked, unqueued endpoint at its descriptor `edp_idx`: the endpoint
/// leaves the endpoint map and its owner's endpoint set, and the container owning the endpoint's page regains one 4K quota.
/// The thread map is left open; the spec that uses this predicate states it.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_released(old_u: KernelU, new_u: KernelU, thrd_ptr: RwLockThreadPtr, edp_idx: int) -> bool {
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let edp_ptr = thread.endpoint_descriptors.spec_index(edp_idx)->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& thread.endpoint_descriptors.spec_index(edp_idx) is Some
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_threads == set![(thrd_ptr, edp_idx as EndpointIdx)]
    &&& endpoint.queue == Seq::<RwLockThreadPtr>::empty()
    &&& new_u.endpoint_map == old_u.endpoint_map.remove(edp_ptr)
    &&& new_u.container_map == Map::new(old_u.container_map.dom(), |c: RwLockContainerPtr| {
        let container = old_u.container_map.spec_index(c);
        ContainerU {
            owned_endpoints: if c == endpoint.owning_container { container.owned_endpoints.remove(edp_ptr) } else { container.owned_endpoints },
            quota_4k: if container.owned_pages.contains(edp_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    })
    &&& new_u == (KernelU { container_map: new_u.container_map, thread_map: new_u.thread_map, endpoint_map: new_u.endpoint_map, ..old_u })
}

/// A process kill credits the caller for an endpoint page owned by its container.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_released_to_process(old_u: KernelU, new_u: KernelU, thrd_ptr: RwLockThreadPtr, index: int, thread_id: CpuId) -> bool {
    let thread = old_u.thread_map[thrd_ptr];
    let edp_ptr = thread.endpoint_descriptors[index]->Some_0;
    let endpoint = old_u.endpoint_map[edp_ptr];
    let caller = old_u.cpu_array[thread_id as int].current_process->Some_0;
    let current_thread = old_u.cpu_array[thread_id as int].current_thread->Some_0;
    &&& index_valid(NUM_CPUS, thread_id)
    &&& old_u.cpu_array[thread_id as int].current_process is Some
    &&& old_u.cpu_array[thread_id as int].current_thread is Some
    &&& old_u.process_map.dom().contains(caller)
    &&& old_u.thread_map.dom().contains(current_thread)
    &&& old_u.thread_map[current_thread].syscall_progress is Some
    &&& old_u.thread_map[current_thread].syscall_progress->Some_0 is KillProcess
    &&& old_u.process_map[caller].lock_state == (LockStateU::WriteLocked { writer: thread_id })
    &&& old_u.process_map[caller].quota_4k < usize::MAX
    &&& old_u.container_map[old_u.process_map[caller].owning_container].owned_pages.contains(edp_ptr)
    &&& thread.endpoint_descriptors[index] is Some
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_threads == set![(thrd_ptr, index as EndpointIdx)]
    &&& endpoint.queue == Seq::<RwLockThreadPtr>::empty()
    &&& new_u.endpoint_map == old_u.endpoint_map.remove(edp_ptr)
    &&& new_u.container_map == Map::new(old_u.container_map.dom(), |c: RwLockContainerPtr| {
        let container = old_u.container_map[c];
        ContainerU {
            owned_endpoints: if c == endpoint.owning_container { container.owned_endpoints.remove(edp_ptr) } else { container.owned_endpoints },
            ..container
        }
    })
    &&& new_u == (KernelU { process_map: old_u.process_map.insert(caller, ProcessU { quota_4k: (old_u.process_map[caller].quota_4k + 1) as usize, ..old_u.process_map[caller] }), container_map: new_u.container_map, thread_map: new_u.thread_map, endpoint_map: new_u.endpoint_map, ..old_u })
}

/// One killed thread write-locked by `thread_id` releases its lowest descriptor holding an endpoint: the descriptor is cleared
/// and its unlocked endpoint, still held elsewhere, drops the reference; the kernel chooses the thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_descriptor_dropped(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map.spec_index(t) != old_u.thread_map.spec_index(t));
    &&& changed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) ==> {
        let thread = old_u.thread_map.spec_index(t);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map.spec_index(t).endpoint_descriptors.spec_index(j) != thread.endpoint_descriptors.spec_index(j));
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: thread_id })
        &&& dropped.len() == 1
        &&& forall|edp_idx: int| #![trigger dropped.contains(edp_idx)] dropped.contains(edp_idx) ==> {
            let edp_ptr = thread.endpoint_descriptors.spec_index(edp_idx)->Some_0;
            let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
            &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] 0 <= j < edp_idx ==> thread.endpoint_descriptors.spec_index(j) is None
            &&& thread.endpoint_descriptors.spec_index(edp_idx) is Some
            &&& old_u.endpoint_map.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& endpoint.owning_threads.len() > 1
            &&& new_u == (KernelU {
                thread_map: old_u.thread_map.insert(t, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(edp_idx, None), ..thread }),
                endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { owning_threads: endpoint.owning_threads.remove((t, edp_idx as EndpointIdx)), ..endpoint }),
                ..old_u
            })
        }
    }
}

/// One killed thread write-locked by `thread_id` releases its lowest descriptor holding an endpoint, which holds the last
/// reference of its unlocked endpoint: the descriptor is cleared and the endpoint is released; the kernel chooses the
/// thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_last_descriptor_released(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map.spec_index(t) != old_u.thread_map.spec_index(t));
    &&& changed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) ==> {
        let thread = old_u.thread_map.spec_index(t);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map.spec_index(t).endpoint_descriptors.spec_index(j) != thread.endpoint_descriptors.spec_index(j));
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: thread_id })
        &&& dropped.len() == 1
        &&& forall|edp_idx: int| #![trigger dropped.contains(edp_idx)] dropped.contains(edp_idx) ==> {
            &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] 0 <= j < edp_idx ==> thread.endpoint_descriptors.spec_index(j) is None
            &&& kernel_u_endpoint_released(old_u, new_u, t, edp_idx)
            &&& new_u.thread_map == old_u.thread_map.insert(t, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(edp_idx, None), ..thread })
        }
    }
}

/// The last endpoint descriptor of a killed thread credits the process-kill caller.
#[verifier::opaque]
pub open spec fn kernel_u_killed_endpoint_released_to_process(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    &&& changed.len() == 1
    &&& forall|thrd_ptr: RwLockThreadPtr| #![trigger changed.contains(thrd_ptr)] changed.contains(thrd_ptr) ==> {
        let thread = old_u.thread_map[thrd_ptr];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[thrd_ptr].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        &&& dropped.len() == 1
        &&& forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) ==> {
            &&& forall|j: int| #![trigger thread.endpoint_descriptors[j]] 0 <= j < index ==> thread.endpoint_descriptors[j] is None
            &&& kernel_u_endpoint_released_to_process(old_u, new_u, thrd_ptr, index, cpu_id)
            &&& new_u.thread_map == old_u.thread_map.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread })
        }
    }
}

/// The unlocked caller of one killed thread write-locked by `cpu_id`, waiting for its reply, is scheduled on shard
/// `cpu_id` of its container with `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else
/// ErrorIpcCalleeExited), and the killed thread drops its caller; the kernel chooses
/// the killed thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_caller_woken(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map.spec_index(t).state is WAITING_REPLY && new_u.thread_map.spec_index(t).state is SCHEDULED);
    &&& woken.len() == 1
    &&& forall|caller_thrd_ptr: RwLockThreadPtr| #![trigger woken.contains(caller_thrd_ptr)] woken.contains(caller_thrd_ptr) ==> {
        let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
        let thrd_ptr = caller_thread.callee->Some_0;
        let thread = old_u.thread_map.spec_index(thrd_ptr);
        let container = old_u.container_map.spec_index(caller_thread.owning_container);
        &&& caller_thread.callee is Some
        &&& old_u.thread_map.dom().contains(thrd_ptr)
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        &&& thread.caller == Some(caller_thrd_ptr)
        &&& caller_thread.lock_state is Unlocked
        &&& new_u == (KernelU {
            container_map: old_u.container_map.insert(caller_thread.owning_container, ContainerU {
                scheduler: container.scheduler.update(cpu_id as int, container.scheduler.spec_index(cpu_id as int).push(caller_thrd_ptr)), ..container
            }),
            thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_thrd_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller_thread.state)), ..caller_thread
            }),
            ..old_u
        })
    }
}

/// The unlocked dangling thread of the killed caller of one killed thread write-locked by `thread_id` is taken over as a
/// write-locked killed thread without a callee, and the killed thread drops its caller; the kernel chooses the killed
/// thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_dangling_caller_taken_over(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map.spec_index(t).state is DANGLING && new_u.thread_map.spec_index(t).state is KILLED);
    &&& taken.len() == 1
    &&& forall|caller_thrd_ptr: RwLockThreadPtr| #![trigger taken.contains(caller_thrd_ptr)] taken.contains(caller_thrd_ptr) ==> {
        let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
        let thrd_ptr = caller_thread.callee->Some_0;
        let thread = old_u.thread_map.spec_index(thrd_ptr);
        &&& caller_thread.callee is Some
        &&& old_u.thread_map.dom().contains(thrd_ptr)
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: thread_id })
        &&& thread.caller == Some(caller_thrd_ptr)
        &&& caller_thread.lock_state is Unlocked
        &&& new_u == (KernelU {
            thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..thread }) .insert(caller_thrd_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: thread_id }, ..caller_thread }),
            ..old_u
        })
    }
}

/// One step of reclaiming write-locked killed threads: releasing a descriptor, waking a caller waiting for a reply,
/// taking over the dangling thread of a killed caller, reclaiming a killed dangling thread, or releasing an endpoint with
/// its last descriptor.
pub open spec fn kernel_u_killed_thread_reclaim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let current_thread = old_u.cpu_array[cpu_id as int].current_thread;
    let caller = old_u.cpu_array[cpu_id as int].current_process->Some_0;
    let process_kill = current_thread is Some && old_u.thread_map.dom().contains(current_thread->Some_0) && old_u.thread_map[current_thread->Some_0].syscall_progress is Some
        && old_u.thread_map[current_thread->Some_0].syscall_progress->Some_0 is KillProcess && old_u.cpu_array[cpu_id as int].current_process is Some && old_u.process_map.dom().contains(caller)
        && old_u.container_map.dom().contains(old_u.process_map[caller].owning_container);
    &&& process_kill ==> new_u.container_map[old_u.process_map[caller].owning_container].quota_4k == old_u.container_map[old_u.process_map[caller].owning_container].quota_4k
    &&& {
        ||| kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id)
        ||| kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id)
        ||| kernel_u_dangling_thread_reclaimed_to_process(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id)
        ||| kernel_u_killed_endpoint_released_to_process(old_u, new_u, cpu_id)
    }
}

/// A killed-thread reclaim step that removes or changes only threads owned by `ctn_ptr`.
pub open spec fn killed_thread_reclaim_within_container(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr) -> bool {
    &&& kernel_u_killed_thread_reclaim_step(old_u, new_u, cpu_id)
    &&& forall|t: RwLockThreadPtr| #![trigger old_u.thread_map.spec_index(t)]
        old_u.thread_map.dom().contains(t) && (!new_u.thread_map.dom().contains(t) || new_u.thread_map.spec_index(t) != old_u.thread_map.spec_index(t)) ==> old_u.thread_map.spec_index(t).owning_container == ctn_ptr
}

/// One staging-thread quota funds a new thread scheduled on shard `cpu_id`, and the staging thread's progress becomes `staging_progress`.
#[verifier::opaque]
pub open spec fn kernel_u_new_thread_changed(
    old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr,
    initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
) -> bool {
    let old_staging = old_u.thread_map.spec_index(staging_thrd_ptr);
    let container = old_u.container_map.spec_index(ctn_ptr);
    let new_thread = new_u.thread_map.spec_index(new_thrd_ptr);
    &&& match edp_ptr {
        Some(e) => old_u.endpoint_map.dom().contains(e) && new_u.endpoint_map == old_u.endpoint_map.insert(e, EndpointU {
            owning_threads: old_u.endpoint_map.spec_index(e).owning_threads.insert((new_thrd_ptr, 0usize)), ..old_u.endpoint_map.spec_index(e)
        }),
        None => new_u.endpoint_map == old_u.endpoint_map,
    }
    &&& new_u.iommu_root_table == old_u.iommu_root_table
    &&& new_u.cpu_tlb == old_u.cpu_tlb
    &&& new_u.iommu_tlb == old_u.iommu_tlb
    &&& new_u.kernel_l4_end == old_u.kernel_l4_end
    &&& new_u.pci_bars == old_u.pci_bars
    &&& new_u.cpu_array == old_u.cpu_array
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u.container_map == old_u.container_map.insert(ctn_ptr, ContainerU {
        owned_threads: container.owned_threads.insert(new_thrd_ptr),
        scheduler: container.scheduler.update(cpu_id as int, container.scheduler.spec_index(cpu_id as int).push(new_thrd_ptr)),
        ..container
    })
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.thread_map.dom().contains(staging_thrd_ptr)
    &&& !old_u.thread_map.dom().contains(new_thrd_ptr)
    &&& old_staging.quota_4k > 0
    &&& new_thread == (ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_container: ctn_ptr,
        owning_proc: prc_ptr, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        endpoint_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { edp_ptr } else { None }),
        blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, pager_endpoint_index: None, error_code: None, regs: initial_regs, syscall_progress: None,
        killed: false,
    })
    &&& new_u.thread_map == old_u.thread_map.insert(staging_thrd_ptr, ThreadU {
        quota_4k: (old_staging.quota_4k as int - 1) as usize, syscall_progress: staging_progress, ..old_staging
    }).insert(new_thrd_ptr, new_thread)
    &&& new_u.process_map == old_u.process_map.insert(prc_ptr, ProcessU {
        owned_threads: old_u.process_map.spec_index(prc_ptr).owned_threads.push(new_thrd_ptr), ..old_u.process_map.spec_index(prc_ptr)
    })
}

/// Cpu `cpu_id` runs a thread in user mode, so it can enter its trap path at `syscall` or an interrupt gate.
#[verifier::opaque]
pub open spec fn kernel_u_trap_enter_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_array.spec_index(cpu_id as int).state is Running
    &&& old_u.cpu_array.spec_index(cpu_id as int).op is User
}

/// Cpu `cpu_id` leaves user mode for its trap path.
#[verifier::opaque]
pub open spec fn kernel_u_trap_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` runs a thread on its trap path, so it can return to user mode at `sysretq` or `iretq`.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_array.spec_index(cpu_id as int).state is Running
    &&& old_u.cpu_array.spec_index(cpu_id as int).op is Trap
}

/// Cpu `cpu_id` returns from its trap path to user mode.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { op: CpuOpState::User, ..old_u.cpu_array.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` runs a thread on its trap path and a killer marked it, so `restore_frame` can divert it to its idle loop.
#[verifier::opaque]
pub open spec fn kernel_u_trap_divert_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is Trap
    &&& cpu.killed
}

/// Cpu `cpu_id` leaves its trap path for its idle loop.
#[verifier::opaque]
pub open spec fn kernel_u_trap_divert_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { op: CpuOpState::Idle, ..old_u.cpu_array.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` is Running in user mode and runs a thread of the thread map, whose registers user code may write.
#[verifier::opaque]
pub open spec fn kernel_u_regs_written_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is User
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
}

/// The registers of the thread cpu `cpu_id` runs become `regs`.
#[verifier::opaque]
pub open spec fn kernel_u_regs_written_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    new_u == (KernelU { thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { regs, ..old_u.thread_map.spec_index(thrd_ptr) }), ..old_u })
}

/// Cpu `cpu_id` is Running on its trap path and runs a thread of the thread map, whose syscall return values may be written.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_values_written_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is Trap
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
}

/// The `rax`, `rdx` and `rsi` registers of the thread cpu `cpu_id` runs take the syscall's return values.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_values_written_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    new_u == (KernelU { thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { regs: Registers { rax, rdx, rsi, ..thread.regs }, ..thread }), ..old_u })
}
/// No other live process in this container uses the process's PCID.
pub open spec fn process_sole_live_pcid_holder(u: KernelU, prc_ptr: RwLockProcessPtr) -> bool {
    let process = u.process_map[prc_ptr];
    forall|other: RwLockProcessPtr| #![trigger u.process_map[other]]
        u.process_map.dom().contains(other) && other != prc_ptr && u.process_map[other].owning_container == process.owning_container && !u.process_map[other].zombie
        ==> u.process_map[other].pcid != process.pcid
}
} // verus!
