use vstd::prelude::*;
use crate::*;

verus! {
/// The live process running on `cpu_id` takes `delta` 4K quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_4k >= delta
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_4k: (container.quota_4k as int - delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` gives `delta` 4K quota back to its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2container_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_4k + delta <= usize::MAX
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_4k >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_4k: (container.quota_4k as int + delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int - delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 4K quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_4k >= delta
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int - delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live running thread on `cpu_id` gives `delta` 4K quota back to its live process without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_thread2process_quota_4k_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_4k + delta <= usize::MAX
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_4k >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int + delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k as int - delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live process running on `cpu_id` takes `delta` 2M quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_2m >= delta
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_2m: (container.quota_2m as int - delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` gives `delta` 2M quota back to its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2container_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_2m + delta <= usize::MAX
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_2m >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_2m: (container.quota_2m as int + delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int - delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 2M quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_2m >= delta
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int - delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_2m: (thread.quota_2m as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live running thread on `cpu_id` gives `delta` 2M quota back to its live process without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_thread2process_quota_2m_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_2m + delta <= usize::MAX
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_2m >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int + delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_2m: (thread.quota_2m as int - delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live process running on `cpu_id` takes `delta` 1G quota from its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_1g >= delta
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_1g: (container.quota_1g as int - delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int + delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` gives `delta` 1G quota back to its live container without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2container_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.quota_1g + delta <= usize::MAX
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_1g >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_1g: (container.quota_1g as int + delta) as usize, ..container }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int - delta) as usize, ..process }),
        ..old_u
    })
}

/// The live process running on `cpu_id` moves `delta` 1G quota to its live running thread without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_1g >= delta
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int - delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_1g: (thread.quota_1g as int + delta) as usize, ..thread }),
        ..old_u
    })
}

/// The live running thread on `cpu_id` gives `delta` 1G quota back to its live process without overflow.
#[verifier::opaque]
pub open spec fn kernel_u_thread2process_quota_1g_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.quota_1g + delta <= usize::MAX
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.quota_1g >= delta
    &&& delta > 0
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { quota_1g: (process.quota_1g as int + delta) as usize, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_1g: (thread.quota_1g as int - delta) as usize, ..thread }),
        ..old_u
    })
}

/// The TLBs of `new_u` are `tlbs`, except that cpu `cpu_id`, which now runs `pcid`, may show nothing under another PCID: the
/// kernel marked it for a flush at its next activation, so the cpu may no longer use what it caches there.
pub open spec fn kernel_u_cpu_tlbs_noncurrent_dropped(new_u: KernelU, tlbs: Map<(CpuId, Pcid), SingleTLB>, cpu_id: CpuId, pcid: Pcid) -> bool {
    &&& new_u.cpu_tlb.dom() == tlbs.dom()
    &&& forall|key: (CpuId, Pcid)| #![trigger new_u.cpu_tlb.spec_index(key)] tlbs.dom().contains(key) && new_u.cpu_tlb.spec_index(key) != tlbs.spec_index(key)
        ==> key.0 == cpu_id && key.1 != pcid && new_u.cpu_tlb.spec_index(key).is_empty()
}

/// The live head `next_thrd_ptr` of shard `cpu_id` starts running on the non-Off cpu `cpu_id`; the live thread the cpu ran, if
/// any, is requeued at the tail of that shard; a flushed PCID is the next thread's process's, flushed only when that process is
/// not the one running on `cpu_id`. The cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`).
#[verifier::opaque]
pub open spec fn kernel_u_context_switch_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, next_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let next = old_u.thrd_mp.spec_index(next_thrd_ptr);
    let requeued = match cpu.current_thrd {
        Some(prev_thrd_ptr) => old_u.thrd_mp.insert(prev_thrd_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..old_u.thrd_mp.spec_index(prev_thrd_ptr)
        }),
        None => old_u.thrd_mp,
    };
    let run_queue = container.run_queues.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& !(cpu.state is Off)
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& run_queue.len() > 0
    &&& run_queue.spec_index(0) == next_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(next_thrd_ptr)
    &&& !next.being_killed
    &&& next.state is SCHEDULED
    &&& next.owning_ctn == cpu.owning_ctn
    &&& old_u.prc_mp.dom().contains(next.owning_prc)
    &&& cpu.current_thrd != Some(next_thrd_ptr)
    &&& cpu.current_prc is Some == cpu.current_thrd is Some
    &&& (cpu.current_thrd is Some ==> {
        let prev = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
        &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
        &&& !prev.being_killed
        &&& prev.state == (ThreadState::RUNNING { cpu_id })
        &&& prev.owning_prc == cpu.current_prc->Some_0
        &&& old_u.prc_mp.dom().contains(cpu.current_prc->Some_0)
        &&& !old_u.prc_mp.spec_index(cpu.current_prc->Some_0).being_killed
    })
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU {
            state: CpuState::Running, op: CpuOpState::Trap, current_prc: Some(next.owning_prc), current_thrd: Some(next_thrd_ptr), ..cpu
        }),
        ctn_mp: old_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(cpu_id as int, match cpu.current_thrd { Some(prev_thrd_ptr) => run_queue.skip(1).push(prev_thrd_ptr), None => run_queue.skip(1) }),
            ..container
        }),
        thrd_mp: requeued.insert(next_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, pending_ret: None, ..next }),
        cpu_tlb: new_u.cpu_tlb,
        ..old_u
    })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        }, cpu_id, old_u.prc_mp.spec_index(next.owning_prc).pcid)
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.prc_mp.spec_index(next.owning_prc).pcid && cpu.current_prc != Some(next.owning_prc)
}

/// The Idle cpu `cpu_id`, whose own shard is empty, takes the live head `thrd_ptr` of shard `victim_cpu_id`, the lowest
/// other nonempty shard of its container's scheduler, onto shard `cpu_id`.
#[verifier::opaque]
pub open spec fn kernel_u_rebalance_pull_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let queues = container.run_queues;
    let victim_queue = queues.spec_index(victim_cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& cpu.state is Idle
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& queues.spec_index(cpu_id as int).len() == 0
    &&& first_nonempty_shard(queues, 0, cpu_id) == Some(victim_cpu_id)
    &&& victim_queue.len() > 0
    &&& victim_queue.spec_index(0) == thrd_ptr
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_ctn == cpu.owning_ctn
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: queues.update(victim_cpu_id as int, victim_queue.skip(1)).update(cpu_id as int, queues.spec_index(cpu_id as int).push(thrd_ptr)),
            ..container
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..thread }),
        ..old_u
    })
}

/// Cpu `cpu_id` serves container `ctn_ptr`: it is owned by `ctn_ptr` and not Off.
pub open spec fn cpu_serves_container(u: KernelU, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId) -> bool {
    index_valid(NUM_CPUS, cpu_id) && u.cpu_arr.spec_index(cpu_id as int).owning_ctn == ctn_ptr && !(u.cpu_arr.spec_index(cpu_id as int).state is Off)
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
    match first_orphan_shard(u, ctn_ptr, cursor as int, cpu_id) { Some(victim_cpu_id) => Some(victim_cpu_id), None => first_orphan_shard(u, ctn_ptr, 0, cpu_id) }
}

/// The non-Off cpu `cpu_id` takes the live head `thrd_ptr` of shard `victim_cpu_id`, whose cpu does not serve the cpu's
/// container, onto the tail of shard `cpu_id`.
#[verifier::opaque]
pub open spec fn kernel_u_rebalance_orphan_pull_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let queues = container.run_queues;
    let victim_queue = queues.spec_index(victim_cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& !(cpu.state is Off)
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& !cpu_serves_container(old_u, cpu.owning_ctn, victim_cpu_id)
    &&& victim_queue.len() > 0
    &&& victim_queue.spec_index(0) == thrd_ptr
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_ctn == cpu.owning_ctn
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: queues.update(victim_cpu_id as int, victim_queue.skip(1)).update(cpu_id as int, queues.spec_index(cpu_id as int).push(thrd_ptr)),
            ..container
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..thread }),
        ..old_u
    })
}

/// The live thread running on `cpu_id` blocks on the live endpoint at `edp_idx` and the CPU goes idle. The cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`).
#[verifier::opaque]
pub open spec fn kernel_u_ipc_block_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool,
) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& cpu.current_prc == Some(thread.owning_prc)
    &&& old_u.prc_mp.dom().contains(thread.owning_prc)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& thread.edp_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
            state: waiting_state, blocking_edp_ptr: Some(edp_ptr), ipc_payload: payload, ..thread
        }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU {
            queue: endpoint.queue.push(thrd_ptr),
            queue_state: if endpoint.queue.len() == 0 {
                match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
            } else { endpoint.queue_state },
            ..endpoint
        }),
        cpu_tlb: new_u.cpu_tlb,
        ..old_u
    })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, if flushed_default_pcid {
            old_u.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old_u.cpu_tlb }, cpu_id, KERNEL_DEFAULT_PCID)
}

/// The live caller running on `cpu_id` hands its CPU to the live receive-call head `callee_thrd_ptr` of the
/// endpoint at `edp_idx`, which records the caller and runs; the caller waits for the reply. A flushed PCID is the
/// callee's process's, flushed only when that process is not the caller's. The cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`).
#[verifier::opaque]
pub open spec fn kernel_u_ipc_call_handoff_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_thrd_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(caller_thrd_ptr)
    &&& cpu.current_prc == Some(caller_thread.owning_prc)
    &&& old_u.prc_mp.dom().contains(caller_thread.owning_prc)
    &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.being_killed
    &&& caller_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& caller_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& caller_thread.edp_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(caller_thrd_ptr)
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == callee_thrd_ptr
    &&& endpoint.queue_state is RECEIVE
    &&& callee_thrd_ptr != caller_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.being_killed
    &&& callee_thread.state is RECEIVING_CALL
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& callee_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& callee_thread.owning_ctn == caller_thread.owning_ctn
    &&& old_u.prc_mp.dom().contains(callee_thread.owning_prc)
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { current_prc: Some(callee_thread.owning_prc), current_thrd: Some(callee_thrd_ptr), ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(caller_thrd_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_thrd_ptr), ..caller_thread })
            .insert(callee_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_thrd_ptr), last_cpu: cpu_id, blocking_edp_ptr: None, ..callee_thread }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        cpu_tlb: new_u.cpu_tlb,
        ..old_u
    })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        }, cpu_id, old_u.prc_mp.spec_index(callee_thread.owning_prc).pcid)
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.prc_mp.spec_index(callee_thread.owning_prc).pcid && cpu.current_prc != Some(callee_thread.owning_prc)
}

/// The live receive-call thread running on `cpu_id` accepts the live calling head `caller_thrd_ptr` of the endpoint
/// at `edp_idx`: the caller is dequeued and waits for the reply, and the callee records it.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_accept_call_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr,
) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(callee_thrd_ptr)
    &&& cpu.current_prc == Some(callee_thread.owning_prc)
    &&& old_u.prc_mp.dom().contains(callee_thread.owning_prc)
    &&& old_u.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.being_killed
    &&& callee_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee_thread.edp_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(callee_thrd_ptr)
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == caller_thrd_ptr
    &&& endpoint.queue_state is SEND
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.being_killed
    &&& caller_thread.state is CALLING
    &&& caller_thread.callee is None
    &&& caller_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& caller_thread.owning_ctn == callee_thread.owning_ctn
    &&& new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(callee_thrd_ptr, ThreadU { caller: Some(caller_thrd_ptr), ..callee_thread })
            .insert(caller_thrd_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt: caller_thread.state->CALLING_in_interrupt }, callee: Some(callee_thrd_ptr), blocking_edp_ptr: None, ..caller_thread }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        ..old_u
    })
}

/// The live callee running on `cpu_id` replies to its recorded caller `caller_thrd_ptr`, which resumes on `cpu_id`,
/// and waits for the next call on the endpoint at `edp_idx`. A flushed PCID is the caller's process's, flushed only when
/// that process is not the callee's. The cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`).
#[verifier::opaque]
pub open spec fn kernel_u_ipc_reply_handoff_changed(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(callee_thrd_ptr)
    &&& cpu.current_prc == Some(callee_thread.owning_prc)
    &&& old_u.prc_mp.dom().contains(callee_thread.owning_prc)
    &&& old_u.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& !callee_thread.being_killed
    &&& callee_thread.state == (ThreadState::RUNNING { cpu_id })
    &&& callee_thread.caller == Some(caller_thrd_ptr)
    &&& callee_thread.callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee_thread.edp_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(callee_thrd_ptr)
    &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.being_killed
    &&& caller_thread.state is WAITING_REPLY
    &&& caller_thread.callee == Some(callee_thrd_ptr)
    &&& caller_thread.owning_ctn == callee_thread.owning_ctn
    &&& old_u.prc_mp.dom().contains(caller_thread.owning_prc)
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { current_prc: Some(caller_thread.owning_prc), current_thrd: Some(caller_thrd_ptr), ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(callee_thrd_ptr, ThreadU {
            state: ThreadState::RECEIVING_CALL, caller: None, blocking_edp_ptr: Some(edp_ptr), ipc_payload: IpcPayload::Empty, ..callee_thread
        }).insert(caller_thrd_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, ..caller_thread }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU {
            queue: endpoint.queue.push(callee_thrd_ptr), queue_state: if endpoint.queue.len() == 0 { EndpointState::RECEIVE } else { endpoint.queue_state }, ..endpoint
        }),
        cpu_tlb: new_u.cpu_tlb,
        ..old_u
    })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, match flushed_pcid {
            Some(pcid) => old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid))),
            None => old_u.cpu_tlb,
        }, cpu_id, old_u.prc_mp.spec_index(caller_thread.owning_prc).pcid)
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable_u(new_u, cpu_id, pcid, new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == old_u.prc_mp.spec_index(caller_thread.owning_prc).pcid && cpu.current_prc != Some(caller_thread.owning_prc)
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
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let peer_thread = old_u.thrd_mp.spec_index(peer_thrd_ptr);
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let container = old_u.ctn_mp.spec_index(peer_thread.owning_ctn);
    let wake_cpu_id = if peer_thread.owning_ctn == thread.owning_ctn { cpu_id } else { peer_thread.last_cpu };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& cpu.current_prc == Some(thread.owning_prc)
    &&& old_u.prc_mp.dom().contains(thread.owning_prc)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& thread.edp_descriptors.spec_index(edp_idx as int) == Some(edp_ptr)
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& !endpoint.queue.contains(thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue.spec_index(0) == peer_thrd_ptr
    &&& (endpoint.queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
    &&& old_u.thrd_mp.dom().contains(peer_thrd_ptr)
    &&& peer_thrd_ptr != thrd_ptr
    &&& !peer_thread.being_killed
    &&& peer_thread.state.is_endpoint_waiting()
    &&& peer_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& old_u.ctn_mp.dom().contains(peer_thread.owning_ctn)
    &&& (cpu_transfer is Some ==> index_valid(NUM_CPUS, cpu_transfer->Some_0.0) && old_u.thrd_mp.dom().contains(cpu_transfer->Some_0.1))
    &&& pci_transfer matches Some((bdf, sender_prc_ptr, receiver_prc_ptr)) ==> {
        &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
        &&& old_u.prc_mp.dom().contains(sender_prc_ptr)
        &&& old_u.prc_mp.dom().contains(receiver_prc_ptr)
        &&& sender_prc_ptr != receiver_prc_ptr
        &&& old_u.prc_mp.spec_index(sender_prc_ptr).pt is Some
        &&& old_u.prc_mp.spec_index(receiver_prc_ptr).pt is Some
        &&& old_u.prc_mp.spec_index(sender_prc_ptr).it matches Some(it) ==> pci_handoff_new_table_did_valid(old_u.iommu_root_table.owners, old_u.iommu_root_table.attached,
            sender_prc_ptr, bdf, it.did, new_u.prc_mp.spec_index(sender_prc_ptr).it->Some_0.did)
    }
    &&& new_u == (KernelU {
        cpu_arr: match cpu_transfer {
            Some((transfer_cpu_id, receiver_thrd_ptr)) => old_u.cpu_arr.update(transfer_cpu_id as int, CpuU {
                owning_ctn: old_u.thrd_mp.spec_index(receiver_thrd_ptr).owning_ctn, ..old_u.cpu_arr.spec_index(transfer_cpu_id as int)
            }),
            None => old_u.cpu_arr,
        },
        ctn_mp: old_u.ctn_mp.insert(peer_thread.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(wake_cpu_id as int, container.run_queues.spec_index(wake_cpu_id as int).push(peer_thrd_ptr)), ..container
        }),
        thrd_mp: old_u.thrd_mp.insert(peer_thrd_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(peer_result), ..peer_thread
        }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        prc_mp: match pci_transfer {
            Some((bdf, sender_prc_ptr, receiver_prc_ptr)) => {
                let sender_process = old_u.prc_mp.spec_index(sender_prc_ptr);
                let receiver_process = old_u.prc_mp.spec_index(receiver_prc_ptr);
                let sender_pagetable = sender_process.pt->Some_0;
                let receiver_pagetable = receiver_process.pt->Some_0;
                let sender_iommu_table = match sender_process.it { Some(iommu_table) => Some(PageTableU { did: new_u.prc_mp.spec_index(sender_prc_ptr).it->Some_0.did, ..iommu_table }), None => None };
                old_u.prc_mp.insert(sender_prc_ptr, ProcessU { it: sender_iommu_table, pt: Some(PageTableU { pci_functions: sender_pagetable.pci_functions.remove(bdf), ..sender_pagetable }), ..sender_process })
                    .insert(receiver_prc_ptr, ProcessU { pt: Some(PageTableU { pci_functions: receiver_pagetable.pci_functions.insert(bdf, 0), ..receiver_pagetable }), ..receiver_process })
            },
            None => old_u.prc_mp,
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
                let old_did = match old_u.prc_mp.spec_index(sender_prc_ptr).it { Some(iommu_table) => iommu_table.did, None => None };
                if old_u.iommu_root_table.attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did is Some {
                    old_u.iommu_tlb.insert(old_did->Some_0, new_u.iommu_tlb.spec_index(old_did->Some_0))
                } else { old_u.iommu_tlb }
            },
            None => old_u.iommu_tlb,
        },
        ..old_u
    })
    &&& pci_transfer matches Some((bdf, sender_prc_ptr, _)) ==> {
        let old_did = match old_u.prc_mp.spec_index(sender_prc_ptr).it { Some(iommu_table) => iommu_table.did, None => None };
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
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let peer_thread = old_u.thrd_mp.spec_index(old_u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0));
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
                let cpu = old_u.cpu_arr.spec_index(transfer_cpu_id as int);
                if sender_thread.owning_ctn == receiver_thread.owning_ctn { RetValueType::ErrorIpcSameContainer }
                else if !index_valid(NUM_CPUS, transfer_cpu_id) || cpu.owning_ctn != sender_thread.owning_ctn { RetValueType::ErrorIpcCpuOwnerMismatch }
                else if !(cpu.state is Off) { RetValueType::ErrorIpcCpuNotOff }
                else if sends { RetValueType::Success } else { RetValueType::SuccessUsize { value: transfer_cpu_id } }
            },
            (IpcPayload::Endpoint { edp_idx: source_edp_idx }, IpcPayload::Endpoint { edp_idx: target_edp_idx }) => {
                if sender_thread.edp_descriptors.spec_index(source_edp_idx as int) is None { RetValueType::ErrorIpcEndpointSourceInvalid }
                else if receiver_thread.edp_descriptors.spec_index(target_edp_idx as int) is Some { RetValueType::ErrorIpcEndpointTargetInUse }
                else { RetValueType::Success }
            },
            (IpcPayload::Pages { va_range: source_range }, IpcPayload::Pages { va_range: target_range }) => {
                if source_range.len != target_range.len { RetValueType::ErrorIpcTypeMismatch }
                else if sender_thread.owning_prc == receiver_thread.owning_prc { RetValueType::ErrorIpcSameProcess }
                else { RetValueType::Success }
            },
            (IpcPayload::Pci { bus: sent_bus, dev: sent_dev, fun: sent_fun }, IpcPayload::Pci { bus: received_bus, dev: received_dev, fun: received_fun }) => {
                if sent_bus != received_bus || sent_dev != received_dev || sent_fun != received_fun { RetValueType::ErrorIpcTypeMismatch }
                else if sender_thread.owning_prc == receiver_thread.owning_prc { RetValueType::ErrorIpcSameProcess }
                else {
                    let bdf = (sent_bus as usize, sent_dev as usize, sent_fun as usize);
                    let sender_functions = old_u.prc_mp.spec_index(sender_thread.owning_prc).pt->Some_0.pci_functions;
                    if !sender_functions.dom().contains(bdf) { RetValueType::ErrorIpcPciOwnerMismatch }
                    else if sender_functions.spec_index(bdf) != 0 { RetValueType::ErrorIpcPciBarMapped }
                    else if old_u.prc_mp.spec_index(receiver_thread.owning_prc).pt->Some_0.pci_functions.dom().len() >= PCI_FUNCTIONS_PER_PROCESS { RetValueType::ErrorIpcPciReceiverFull }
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
        &&& ctn_ptr is Some ==> old_u.cpu_arr.spec_index(key.0 as int).owning_ctn == ctn_ptr->Some_0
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
    &&& old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn == ctn_ptr
    &&& pcid_valid(pcid)
    &&& pcid != KERNEL_DEFAULT_PCID
    &&& new_u.cpu_tlb == old_u.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& cpu_tlb_va_range_flushed_u(new_u, cpu_id, pcid, start_va, len, stride_2m, old_u.cpu_tlb.spec_index((cpu_id, pcid)), new_u.cpu_tlb.spec_index((cpu_id, pcid)))
    &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..old_u })
}

/// Only `prc_ptr` changes: its quota of `size` increases and every other field stays.
#[verifier::opaque]
pub open spec fn kernel_u_process_quota_increased(old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr, size: PageSize) -> bool {
    let old_process = old_u.prc_mp.spec_index(prc_ptr);
    let new_process = new_u.prc_mp.spec_index(prc_ptr);
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& match size {
        PageSize::SZ4k => new_process.quota_4k > old_process.quota_4k && new_process == (ProcessU { quota_4k: new_process.quota_4k, ..old_process }),
        PageSize::SZ2m => new_process.quota_2m > old_process.quota_2m && new_process == (ProcessU { quota_2m: new_process.quota_2m, ..old_process }),
        PageSize::SZ1g => new_process.quota_1g > old_process.quota_1g && new_process == (ProcessU { quota_1g: new_process.quota_1g, ..old_process }),
    }
    &&& new_u == (KernelU { prc_mp: old_u.prc_mp.insert(prc_ptr, new_process), ..old_u })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 4K quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_4k_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.ctn_mp.dom().filter(|c: RwLockContainerPtr| old_u.ctn_mp.spec_index(c) != new_u.ctn_mp.spec_index(c));
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& new_u.ctn_mp != old_u.ctn_mp
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.ctn_mp.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.ctn_mp.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.ctn_mp.spec_index(c).quota_4k > old_u.ctn_mp.spec_index(c).quota_4k
        &&& new_u.ctn_mp.spec_index(c) == (ContainerU { quota_4k: new_u.ctn_mp.spec_index(c).quota_4k, ..old_u.ctn_mp.spec_index(c) })
    }
    &&& new_u == (KernelU { ctn_mp: new_u.ctn_mp, ..old_u })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 2M quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_2m_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.ctn_mp.dom().filter(|c: RwLockContainerPtr| old_u.ctn_mp.spec_index(c) != new_u.ctn_mp.spec_index(c));
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& new_u.ctn_mp != old_u.ctn_mp
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.ctn_mp.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.ctn_mp.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.ctn_mp.spec_index(c).quota_2m > old_u.ctn_mp.spec_index(c).quota_2m
        &&& new_u.ctn_mp.spec_index(c) == (ContainerU { quota_2m: new_u.ctn_mp.spec_index(c).quota_2m, ..old_u.ctn_mp.spec_index(c) })
    }
    &&& new_u == (KernelU { ctn_mp: new_u.ctn_mp, ..old_u })
}

/// Exactly one container changes: `ctn_ptr` or one of its ancestors gains 1G quota and keeps every other field.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_1g_increased(old_u: KernelU, new_u: KernelU, ctn_ptr: RwLockContainerPtr) -> bool {
    let changed = old_u.ctn_mp.dom().filter(|c: RwLockContainerPtr| old_u.ctn_mp.spec_index(c) != new_u.ctn_mp.spec_index(c));
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& new_u.ctn_mp != old_u.ctn_mp
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom()
    &&& changed.len() == 1
    &&& forall|c: RwLockContainerPtr| #![trigger changed.contains(c)] #![trigger new_u.ctn_mp.spec_index(c)] changed.contains(c) ==> {
        &&& c == ctn_ptr || old_u.ctn_mp.spec_index(ctn_ptr).uppertree_seq.contains(c)
        &&& new_u.ctn_mp.spec_index(c).quota_1g > old_u.ctn_mp.spec_index(c).quota_1g
        &&& new_u.ctn_mp.spec_index(c) == (ContainerU { quota_1g: new_u.ctn_mp.spec_index(c).quota_1g, ..old_u.ctn_mp.spec_index(c) })
    }
    &&& new_u == (KernelU { ctn_mp: new_u.ctn_mp, ..old_u })
}

#[verifier::opaque]
pub open spec fn kernel_u_container_root_published(
    old_u: KernelU, new_u: KernelU, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, transfer_cpu_id: CpuId, funding: usize, process_quota: usize,
    moved: Set<PagePtr>, thread_pg_ptr: PagePtr, progress: Option<SyscallProgress>, thread_id: LockThreadId,
) -> bool {
    let actual_moved = old_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.difference(new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs);
    let ancestors = old_u.ctn_mp.spec_index(parent_ctn_ptr).uppertree_seq.push(parent_ctn_ptr);
    &&& old_u.ctn_mp.dom().contains(parent_ctn_ptr)
    &&& !old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& !old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& funding >= process_quota
    &&& old_u.thrd_mp.spec_index(thrd_ptr).quota_4k >= 8 + funding
    &&& old_u.thrd_mp.spec_index(thrd_ptr).quota_2m >= 2
    &&& old_u.cpu_arr.spec_index(transfer_cpu_id as int).state is Off
    &&& old_u.cpu_arr.spec_index(transfer_cpu_id as int).owning_ctn == parent_ctn_ptr
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom().insert(child_ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp.spec_index(c)] old_u.ctn_mp.dom().contains(c) ==> new_u.ctn_mp.spec_index(c) == (ContainerU {
            children: if c == parent_ctn_ptr { old_u.ctn_mp.spec_index(c).children.push(child_ctn_ptr) } else { old_u.ctn_mp.spec_index(c).children },
            subtree_set: if ancestors.contains(c) { old_u.ctn_mp.spec_index(c).subtree_set.insert(child_ctn_ptr) } else { old_u.ctn_mp.spec_index(c).subtree_set },
            owned_pgs: if c == parent_ctn_ptr { new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs } else { old_u.ctn_mp.spec_index(c).owned_pgs },
            ..old_u.ctn_mp.spec_index(c)
        })
    &&& new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.subset_of(old_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs)
    &&& actual_moved == moved
    &&& !moved.contains(thread_pg_ptr)
    &&& new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.contains(thread_pg_ptr)
    &&& moved.contains(child_ctn_ptr) && moved.contains(prc_ptr) && moved.contains(new_u.ctn_mp.spec_index(child_ctn_ptr).cpu_set)
    &&& new_u.ctn_mp.spec_index(child_ctn_ptr) == (ContainerU {
        lock_state: LockStateU::WriteLocked { writer: thread_id }, write_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
        root_prc: prc_ptr, owned_prcs: set![prc_ptr], owned_thrds: Set::empty(), owned_edps: Set::empty(), owned_pgs: moved,
        parent: Some(parent_ctn_ptr), depth: (old_u.ctn_mp.spec_index(parent_ctn_ptr).depth + 1) as usize, run_queues: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        cpu_set: new_u.ctn_mp.spec_index(child_ctn_ptr).cpu_set, cpu_set_lock: LockStateU::WriteLocked { writer: thread_id },
        cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: pcid_initial_free_stack(),
        quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, being_killed: false, cpu_set_killed: false,
    })
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: thread_id }, ..old_u.cpu_arr.spec_index(transfer_cpu_id as int) }),
        ctn_mp: new_u.ctn_mp,
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: thread_id }, zombie: false,
            pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: thread_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() }),
            it: None, pcid: 1usize, owning_ctn: child_ctn_ptr, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
            quota_4k: (old_u.thrd_mp.spec_index(thrd_ptr).quota_4k - 8 - funding) as usize, quota_2m: (old_u.thrd_mp.spec_index(thrd_ptr).quota_2m - 2) as usize,
            syscall_progress: progress, ..old_u.thrd_mp.spec_index(thrd_ptr)
        }),
        ..old_u
    })
}

#[verifier::opaque]
pub open spec fn kernel_u_cpu_and_page_owner_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source_ctn_ptr: RwLockContainerPtr, target_ctn_ptr: RwLockContainerPtr, pg_ptr: PagePtr) -> bool {
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, owning_ctn: target_ctn_ptr, ..old_u.cpu_arr.spec_index(cpu_id as int) }),
        ctn_mp: old_u.ctn_mp.insert(source_ctn_ptr, ContainerU {
            cpu_set_lock: LockStateU::Unlocked, owned_pgs: old_u.ctn_mp.spec_index(source_ctn_ptr).owned_pgs.remove(pg_ptr), ..old_u.ctn_mp.spec_index(source_ctn_ptr)
        }).insert(target_ctn_ptr, ContainerU { cpu_set_lock: LockStateU::Unlocked, owned_pgs: old_u.ctn_mp.spec_index(target_ctn_ptr).owned_pgs.insert(pg_ptr), ..old_u.ctn_mp.spec_index(target_ctn_ptr) }),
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
    let parent_container = old_u.ctn_mp.spec_index(parent_ctn_ptr);
    let child_container = new_u.ctn_mp.spec_index(child_ctn_ptr);
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let transfer_cpu = old_u.cpu_arr.spec_index(transfer_cpu_id as int);
    let moved = parent_container.owned_pgs.difference(new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs);
    let ancestors = parent_container.uppertree_seq.push(parent_ctn_ptr);
    &&& old_u.ctn_mp.dom().contains(parent_ctn_ptr)
    &&& !old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& !old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& funding >= process_quota
    &&& thread.quota_4k >= 8 + funding
    &&& thread.quota_2m >= 2
    &&& transfer_cpu.state is Off
    &&& transfer_cpu.owning_ctn == parent_ctn_ptr
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom().insert(child_ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp.spec_index(c)] old_u.ctn_mp.dom().contains(c) ==> new_u.ctn_mp.spec_index(c) == (ContainerU {
            children: if c == parent_ctn_ptr { old_u.ctn_mp.spec_index(c).children.push(child_ctn_ptr) } else { old_u.ctn_mp.spec_index(c).children },
            subtree_set: if ancestors.contains(c) { old_u.ctn_mp.spec_index(c).subtree_set.insert(child_ctn_ptr) } else { old_u.ctn_mp.spec_index(c).subtree_set },
            owned_pgs: if c == parent_ctn_ptr { new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs } else { old_u.ctn_mp.spec_index(c).owned_pgs },
            cpu_set_lock: if c == parent_ctn_ptr { LockStateU::Unlocked } else { old_u.ctn_mp.spec_index(c).cpu_set_lock },
            ..old_u.ctn_mp.spec_index(c)
        })
    &&& new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.subset_of(parent_container.owned_pgs)
    &&& moved.len() == 2 * 512 + 9 + funding
    &&& moved.contains(child_ctn_ptr) && moved.contains(prc_ptr) && moved.contains(child_container.cpu_set)
    &&& child_container == (ContainerU {
        lock_state: LockStateU::WriteLocked { writer: thread_id }, write_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
        root_prc: prc_ptr, owned_prcs: set![prc_ptr], owned_thrds: Set::empty(), owned_edps: Set::empty(), owned_pgs: moved,
        parent: Some(parent_ctn_ptr), depth: (parent_container.depth + 1) as usize, run_queues: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        cpu_set: child_container.cpu_set, cpu_set_lock: LockStateU::Unlocked,
        cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: pcid_initial_free_stack(),
        quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, being_killed: false, cpu_set_killed: false,
    })
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, owning_ctn: child_ctn_ptr, ..transfer_cpu }),
        ctn_mp: new_u.ctn_mp,
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: thread_id }, zombie: false,
            pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: thread_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() }),
            it: None, pcid: 1usize, owning_ctn: child_ctn_ptr, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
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
    pub source_thrd: RwLockThreadPtr,
    pub target: RwLockProcessPtr,
    pub quota_thrd: RwLockThreadPtr,
    pub target_ctn: RwLockContainerPtr,
    pub transfer_source: Option<RwLockContainerPtr>,
}

/// The objects of the share recorded by the thread running on `cpu_id`: a new process shares into
/// its recorded child, a new container into its recorded child container's root process, and a
/// pages rendezvous from the sender into the receiver, which is the recorded peer exactly when the
/// peer was dequeued into transit while receiving, and a caller share from the running thread into the process of its
/// recorded caller, which pays, inside the running thread's container.
pub open spec fn share_4k_objects(u: KernelU, cpu_id: CpuId) -> Share4kObjects {
    let thrd_ptr = u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    match thread.syscall_progress->Some_0->Share4k_origin {
        Share4kOrigin::NewProcess(record) => Share4kObjects {
            source_thrd: thrd_ptr, target: record.child->Some_0, quota_thrd: thrd_ptr, target_ctn: thread.owning_ctn, transfer_source: None,
        },
        Share4kOrigin::NewContainer(record) => Share4kObjects {
            source_thrd: thrd_ptr, target: u.ctn_mp.spec_index(record.child_ctn->Some_0).root_prc, quota_thrd: thrd_ptr,
            target_ctn: record.child_ctn->Some_0, transfer_source: Some(thread.owning_ctn),
        },
        Share4kOrigin::IpcPages { peer: peer_thrd_ptr } => {
            let receiver_thrd_ptr = if u.thrd_mp.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { peer_thrd_ptr } else { thrd_ptr };
            Share4kObjects {
                source_thrd: if u.thrd_mp.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { thrd_ptr } else { peer_thrd_ptr },
                target: u.thrd_mp.spec_index(receiver_thrd_ptr).owning_prc, quota_thrd: receiver_thrd_ptr,
                target_ctn: u.thrd_mp.spec_index(receiver_thrd_ptr).owning_ctn, transfer_source: None,
            }
        },
        Share4kOrigin::ShareCaller4k => {
            let caller_thrd_ptr = thread.caller->Some_0;
            Share4kObjects {
                source_thrd: thrd_ptr, target: u.thrd_mp.spec_index(caller_thrd_ptr).owning_prc, quota_thrd: caller_thrd_ptr,
                target_ctn: thread.owning_ctn, transfer_source: None,
            }
        },
    }
}

/// The cpu is write-locked by itself and its running thread is write-locked while the thread records a share, as is the peer
/// of a pages rendezvous, which is in transit with the running thread; a caller share names a present recorded caller.
pub open spec fn share_4k_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_thrd is Some
    &&& u.thrd_mp.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is Share4k
    &&& origin is IpcPages ==> {
        let peer_thrd_ptr = origin->IpcPages_peer;
        let peer_thread = u.thrd_mp.spec_index(peer_thrd_ptr);
        &&& u.thrd_mp.dom().contains(peer_thrd_ptr)
        &&& peer_thread.lock_state is WriteLocked
        &&& peer_thread.state is IPC_TRANSIT
        &&& peer_thread.state->IPC_TRANSIT_partner == thrd_ptr
    }
    &&& origin is ShareCaller4k ==> thread.caller is Some && u.thrd_mp.dom().contains(thread.caller->Some_0)
}

/// `ctn_ptr`, the running thread's container or a direct child of that live, non-zombie container, records an
/// offline request for `target_cpu_id`, a non-Off cpu it owns whose request bit is clear.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_offline_request_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& cpu.owning_ctn == ctn_ptr || (container.parent == Some(cpu.owning_ctn) && old_u.ctn_mp.dom().contains(cpu.owning_ctn)
        && !old_u.ctn_mp.spec_index(cpu.owning_ctn).being_killed && !old_u.ctn_mp.spec_index(cpu.owning_ctn).zombie)
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn == ctn_ptr
    &&& !(old_u.cpu_arr.spec_index(target_cpu_id as int).state is Off)
    &&& container.cpu_offline_requests.len() == NUM_CPUS
    &&& !container.cpu_offline_requests.spec_index(target_cpu_id as int)
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(target_cpu_id as int, true), ..container }),
        ..old_u
    })
}

/// `target_cpu_id`, an Off cpu owned by `ctn_ptr`, the running thread's container or a direct child of that
/// live, non-zombie container, becomes Idle.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_online_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let target_cpu = old_u.cpu_arr.spec_index(target_cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& cpu.owning_ctn == ctn_ptr || (old_u.ctn_mp.spec_index(ctn_ptr).parent == Some(cpu.owning_ctn) && old_u.ctn_mp.dom().contains(cpu.owning_ctn)
        && !old_u.ctn_mp.spec_index(cpu.owning_ctn).being_killed && !old_u.ctn_mp.spec_index(cpu.owning_ctn).zombie)
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.cpu_arr.len() == NUM_CPUS
    &&& target_cpu.owning_ctn == ctn_ptr
    &&& target_cpu.state is Off
    &&& new_u == (KernelU { cpu_arr: old_u.cpu_arr.update(target_cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..target_cpu }), ..old_u })
}

/// The running process, alive, with `(bus, device, function)` in its page table's PCI function array and an IOMMU table,
/// attaches DMA translation to that function. The table keeps its DID, or adopts the function's candidate DID when it has none; nothing
/// else changes.
#[verifier::opaque]
pub open spec fn kernel_u_pci_attach_dma_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let attached = old_u.iommu_root_table.attached;
    let iommu_table = process.it->Some_0;
    let did = match iommu_table.did { Some(did) => did, None => pci_bdf_flat_index(bus, device, function) };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc is Some
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& pci_bdf_valid(bus, device, function)
    &&& process.pt is Some
    &&& process.pt->Some_0.pci_functions.dom().contains((bus, device, function))
    &&& process.it is Some
    &&& !attached.spec_index(bus as int).spec_index(device as int).spec_index(function as int)
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { it: Some(PageTableU { did: Some(did), ..iommu_table }), ..process }),
        iommu_root_table: IommuRootTableU { attached: per_bdf_update(attached, bus as int, device as int, function as int, true), ..old_u.iommu_root_table },
        ..old_u
    })
}

/// The running process, alive and the root process of the root container (it has no parent and its container has none),
/// claims the unowned function `(bus, device, function)` into its page table's PCI function array, which has a free entry:
/// the function becomes owned by the process with no BAR mapping; nothing else changes.
#[verifier::opaque]
pub open spec fn kernel_u_pci_claim_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let pagetable = process.pt->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.current_prc is Some
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& !process.being_killed
    &&& process.parent is None
    &&& old_u.ctn_mp.dom().contains(process.owning_ctn)
    &&& old_u.ctn_mp.spec_index(process.owning_ctn).parent is None
    &&& pci_bdf_valid(bus, device, function)
    &&& old_u.iommu_root_table.owners.spec_index(bus as int).spec_index(device as int).spec_index(function as int) is None
    &&& process.pt is Some
    &&& pagetable.pci_functions.dom().len() < PCI_FUNCTIONS_PER_PROCESS
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { pci_functions: pagetable.pci_functions.insert((bus, device, function), 0), ..pagetable }), ..process }),
        iommu_root_table: IommuRootTableU { owners: per_bdf_update(old_u.iommu_root_table.owners, bus as int, device as int, function as int, Some(prc_ptr)), ..old_u.iommu_root_table },
        ..old_u
    })
}

/// The non-Off cpu `cpu_id`, whose container `C` has a pending request for it, goes Off and unlocked: its running
/// thread, if any, is requeued at the tail of shard `cpu_id` of `C`'s scheduler, `C`'s request bit for the cpu is
/// cleared, and the cpu's TLB entries are flushed except an unflushed default-PCID entry.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_went_off(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_default_pcid: bool) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let requeued = match cpu.current_thrd {
        Some(prev_thrd_ptr) => old_u.thrd_mp.insert(prev_thrd_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..old_u.thrd_mp.spec_index(prev_thrd_ptr) }),
        None => old_u.thrd_mp,
    };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_arr.len() == NUM_CPUS
    &&& !(cpu.state is Off)
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& container.cpu_offline_requests.len() == NUM_CPUS
    &&& container.cpu_offline_requests.spec_index(cpu_id as int)
    &&& cpu.current_prc is Some == cpu.current_thrd is Some
    &&& (cpu.current_thrd is Some ==> {
        let prev = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
        &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
        &&& !prev.being_killed
        &&& prev.state == (ThreadState::RUNNING { cpu_id })
        &&& prev.owning_prc == cpu.current_prc->Some_0
        &&& old_u.prc_mp.dom().contains(cpu.current_prc->Some_0)
        &&& !old_u.prc_mp.spec_index(cpu.current_prc->Some_0).being_killed
    })
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, state: CpuState::Off, op: CpuOpState::Off, current_prc: None, current_thrd: None, ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU {
            run_queues: match cpu.current_thrd {
                Some(prev_thrd_ptr) => container.run_queues.update(cpu_id as int, container.run_queues.spec_index(cpu_id as int).push(prev_thrd_ptr)),
                None => container.run_queues,
            },
            cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
            ..container
        }),
        thrd_mp: requeued,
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
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& !old_u.edp_mp.dom().contains(edp_ptr)
    &&& edp_idx_valid(edp_idx)
    &&& thread.quota_4k > 0
    &&& thread.edp_descriptors.spec_index(edp_idx as int) is None
    &&& new_u == (KernelU {
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU {
            lock_state: LockStateU::Unlocked, queue: Seq::empty(), queue_state: EndpointState::RECEIVE, owning_thrds: set![(thrd_ptr, edp_idx)],
            owning_ctn: ctn_ptr, being_killed: false,
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
            quota_4k: (thread.quota_4k as int - 1) as usize, edp_descriptors: thread.edp_descriptors.update(edp_idx as int, Some(edp_ptr)),
            syscall_progress: None, ..thread
        }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { owned_edps: container.owned_edps.insert(edp_ptr), ..container }),
        ..old_u
    })
}

/// The running thread `thrd_ptr` exits from `cpu_id`, which goes idle. The thread leaves the thread map and its
/// container's thread set; its process drops it and absorbs its quota; a process left without threads becomes a zombie, shows
/// no page table or IOMMU table, and, when no other live process of its container has its PCID, pushes that PCID onto the
/// container's free PCIDs; a zombie root process makes its container a
/// zombie; the container owning the thread's page regains one 4K quota; and at most the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB
/// entry is flushed. The cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`).
#[verifier::opaque]
pub open spec fn kernel_u_thread_exit_changed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool) -> bool {
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let prc_ptr = thread.owning_prc;
    let ctn_ptr = thread.owning_ctn;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let threads = process.owned_thrds.remove_value(thrd_ptr);
    let zombie = threads.len() == 0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& new_u.ctn_mp.dom() == old_u.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp.spec_index(c)]
        old_u.ctn_mp.dom().contains(c) ==> {
            let container = old_u.ctn_mp.spec_index(c);
            let quota_4k = if container.owned_pgs.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
            new_u.ctn_mp.spec_index(c) == if c == ctn_ptr {
                ContainerU {
                    zombie: container.zombie || (zombie && container.root_prc == prc_ptr), owned_thrds: container.owned_thrds.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(process.pcid) } else { container.free_pcids }, ..container
                }
            } else { ContainerU { quota_4k, ..container } }
        }
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..old_u.cpu_arr.spec_index(cpu_id as int) }),
        ctn_mp: new_u.ctn_mp,
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU {
            zombie, pt: if zombie { None } else { process.pt }, it: if zombie { None } else { process.it },
            quota_4k: (process.quota_4k + thread.quota_4k) as usize, quota_2m: (process.quota_2m + thread.quota_2m) as usize,
            quota_1g: (process.quota_1g + thread.quota_1g) as usize, owned_thrds: threads, ..process
        }),
        thrd_mp: old_u.thrd_mp.remove(thrd_ptr),
        cpu_tlb: new_u.cpu_tlb,
        ..old_u
    })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, if flushed_default_pcid {
            old_u.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old_u.cpu_tlb }, cpu_id, KERNEL_DEFAULT_PCID)
}

/// One killed dangling thread, write-locked by `thread_id`, linked to no thread, listed by no process, and holding no
/// descriptor, leaves the thread map and its container's thread set, and the container owning its page regains one 4K quota; the kernel chooses the
/// dangling thread.
#[verifier::opaque]
pub open spec fn kernel_u_dangling_thread_reclaimed(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    &&& new_u.thrd_mp.dom().subset_of(old_u.thrd_mp.dom())
    &&& removed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger removed.contains(t)]
        removed.contains(t) ==> {
            let dangling = old_u.thrd_mp.spec_index(t);
            &&& dangling.state is KILLED
            &&& dangling.lock_state == (LockStateU::WriteLocked { writer: thread_id })
            &&& dangling.caller is None
            &&& dangling.callee is None
            &&& forall|p: RwLockProcessPtr| #![trigger old_u.prc_mp.spec_index(p).owned_thrds.contains(t)] old_u.prc_mp.dom().contains(p) ==> !old_u.prc_mp.spec_index(p).owned_thrds.contains(t)
            &&& forall|j: int| #![trigger dangling.edp_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> dangling.edp_descriptors.spec_index(j) is None
            &&& new_u == (KernelU {
                ctn_mp: Map::new(old_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
                    let container = old_u.ctn_mp.spec_index(c);
                    ContainerU {
                        owned_thrds: if c == dangling.owning_ctn { container.owned_thrds.remove(t) } else { container.owned_thrds },
                        quota_4k: if container.owned_pgs.contains(t) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
                    }
                }),
                thrd_mp: old_u.thrd_mp.remove(t),
                ..old_u
            })
        }
}

/// `u` with the dead thread `t` freed: it leaves the thread map and its container's thread set, and its page's 4K quota is refunded,
/// to the process `refund_prc` when that is Some and the process's container owns the page, else to the container that owns the page.
pub open spec fn kernel_u_dead_thread_freed(u: KernelU, t: RwLockThreadPtr, refund_prc: Option<RwLockProcessPtr>) -> KernelU {
    let dead = u.thrd_mp.spec_index(t);
    let to_process = refund_prc is Some && u.ctn_mp.spec_index(u.prc_mp.spec_index(refund_prc->Some_0).owning_ctn).owned_pgs.contains(t);
    KernelU {
        ctn_mp: Map::new(u.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = u.ctn_mp.spec_index(c);
            ContainerU {
                owned_thrds: if c == dead.owning_ctn { container.owned_thrds.remove(t) } else { container.owned_thrds },
                quota_4k: if container.owned_pgs.contains(t) && !to_process { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
            }
        }),
        prc_mp: if to_process {
            u.prc_mp.insert(refund_prc->Some_0, ProcessU { quota_4k: (u.prc_mp.spec_index(refund_prc->Some_0).quota_4k + 1) as usize, ..u.prc_mp.spec_index(refund_prc->Some_0) })
        } else { u.prc_mp },
        thrd_mp: u.thrd_mp.remove(t),
        ..u
    }
}

/// One killed dangling thread write-locked by `cpu_id`, linked to no thread and holding no descriptor, leaves the thread
/// map and its container's thread set during a process kill; its page belongs to the container of the killer's process,
/// and that process, write-locked by `cpu_id`, gains one 4K quota instead of the container.
#[verifier::opaque]
pub open spec fn kernel_u_dangling_thread_reclaimed_refunding_killer_process(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_prc_ptr = cpu.current_prc->Some_0;
    let killer_thrd_ptr = cpu.current_thrd->Some_0;
    let killer_process = old_u.prc_mp.spec_index(killer_prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.prc_mp.dom().contains(killer_prc_ptr)
    &&& old_u.thrd_mp.dom().contains(killer_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(killer_thrd_ptr).syscall_progress is Some
    &&& old_u.thrd_mp.spec_index(killer_thrd_ptr).syscall_progress->Some_0 is KillProcess
    &&& killer_process.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& killer_process.quota_4k < usize::MAX
    &&& new_u.thrd_mp.dom().subset_of(old_u.thrd_mp.dom())
    &&& removed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger removed.contains(t)]
        removed.contains(t) ==> {
            let dangling = old_u.thrd_mp.spec_index(t);
            &&& old_u.ctn_mp.spec_index(killer_process.owning_ctn).owned_pgs.contains(t)
            &&& dangling.state is KILLED
            &&& dangling.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& dangling.caller is None
            &&& dangling.callee is None
            &&& forall|p: RwLockProcessPtr| #![trigger old_u.prc_mp.spec_index(p).owned_thrds.contains(t)] old_u.prc_mp.dom().contains(p) ==> !old_u.prc_mp.spec_index(p).owned_thrds.contains(t)
            &&& forall|j: int| #![trigger dangling.edp_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> dangling.edp_descriptors.spec_index(j) is None
            &&& new_u == (KernelU {
                ctn_mp: Map::new(old_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
                    let container = old_u.ctn_mp.spec_index(c);
                    ContainerU {
                        owned_thrds: if c == dangling.owning_ctn { container.owned_thrds.remove(t) } else { container.owned_thrds },
                        ..container
                    }
                }),
                prc_mp: old_u.prc_mp.insert(killer_prc_ptr, ProcessU { quota_4k: (killer_process.quota_4k + 1) as usize, ..killer_process }),
                thrd_mp: old_u.thrd_mp.remove(t),
                ..old_u
            })
        }
}

/// Thread `thrd_ptr` drops the last reference of the unlocked, unqueued endpoint at its descriptor `edp_idx`: the endpoint
/// leaves the endpoint map and its owner's endpoint set, and the container owning the endpoint's page regains one 4K quota.
/// The thread map is left open; the spec that uses this predicate states it.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_released(old_u: KernelU, new_u: KernelU, thrd_ptr: RwLockThreadPtr, edp_idx: int) -> bool {
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& thread.edp_descriptors.spec_index(edp_idx) is Some
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_thrds == set![(thrd_ptr, edp_idx as EndpointIdx)]
    &&& endpoint.queue == Seq::<RwLockThreadPtr>::empty()
    &&& new_u.edp_mp == old_u.edp_mp.remove(edp_ptr)
    &&& new_u.ctn_mp == Map::new(old_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
        let container = old_u.ctn_mp.spec_index(c);
        ContainerU {
            owned_edps: if c == endpoint.owning_ctn { container.owned_edps.remove(edp_ptr) } else { container.owned_edps },
            quota_4k: if container.owned_pgs.contains(edp_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    })
    &&& new_u == (KernelU { ctn_mp: new_u.ctn_mp, thrd_mp: new_u.thrd_mp, edp_mp: new_u.edp_mp, ..old_u })
}

/// Thread `thrd_ptr` drops the last reference of the unlocked, unqueued endpoint at its descriptor `edp_idx` during a process
/// kill: the endpoint leaves the endpoint map and its owner's endpoint set; its page belongs to the container of the killer's
/// process, and that process, write-locked by `cpu_id`, gains one 4K quota; no container quota changes.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_released_refunding_killer_process(old_u: KernelU, new_u: KernelU, thrd_ptr: RwLockThreadPtr, edp_idx: int, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_prc_ptr = cpu.current_prc->Some_0;
    let killer_thrd_ptr = cpu.current_thrd->Some_0;
    let killer_process = old_u.prc_mp.spec_index(killer_prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.prc_mp.dom().contains(killer_prc_ptr)
    &&& old_u.thrd_mp.dom().contains(killer_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(killer_thrd_ptr).syscall_progress is Some
    &&& old_u.thrd_mp.spec_index(killer_thrd_ptr).syscall_progress->Some_0 is KillProcess
    &&& killer_process.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& killer_process.quota_4k < usize::MAX
    &&& old_u.ctn_mp.spec_index(killer_process.owning_ctn).owned_pgs.contains(edp_ptr)
    &&& thread.edp_descriptors.spec_index(edp_idx) is Some
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_thrds == set![(thrd_ptr, edp_idx as EndpointIdx)]
    &&& endpoint.queue == Seq::<RwLockThreadPtr>::empty()
    &&& new_u.edp_mp == old_u.edp_mp.remove(edp_ptr)
    &&& new_u.ctn_mp == Map::new(old_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
        let container = old_u.ctn_mp.spec_index(c);
        ContainerU {
            owned_edps: if c == endpoint.owning_ctn { container.owned_edps.remove(edp_ptr) } else { container.owned_edps },
            ..container
        }
    })
    &&& new_u == (KernelU { prc_mp: old_u.prc_mp.insert(killer_prc_ptr, ProcessU { quota_4k: (killer_process.quota_4k + 1) as usize, ..killer_process }), ctn_mp: new_u.ctn_mp, thrd_mp: new_u.thrd_mp, edp_mp: new_u.edp_mp, ..old_u })
}

/// One killed thread, or a kill victim waiting for a reply, write-locked by `thread_id` releases its lowest descriptor holding an endpoint: the descriptor is cleared
/// and its unlocked endpoint, still held elsewhere, drops the reference; the kernel chooses the thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_descriptor_dropped(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp.spec_index(t) != old_u.thrd_mp.spec_index(t));
    &&& changed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) ==> {
        let thread = old_u.thrd_mp.spec_index(t);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp.spec_index(t).edp_descriptors.spec_index(j) != thread.edp_descriptors.spec_index(j));
        &&& thread.state is KILLED || thread.state is WAITING_REPLY
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: thread_id })
        &&& dropped.len() == 1
        &&& forall|edp_idx: int| #![trigger dropped.contains(edp_idx)] dropped.contains(edp_idx) ==> {
            let edp_ptr = thread.edp_descriptors.spec_index(edp_idx)->Some_0;
            let endpoint = old_u.edp_mp.spec_index(edp_ptr);
            &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] 0 <= j < edp_idx ==> thread.edp_descriptors.spec_index(j) is None
            &&& thread.edp_descriptors.spec_index(edp_idx) is Some
            &&& old_u.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& endpoint.owning_thrds.len() > 1
            &&& new_u == (KernelU {
                thrd_mp: old_u.thrd_mp.insert(t, ThreadU { edp_descriptors: thread.edp_descriptors.update(edp_idx, None), ..thread }),
                edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { owning_thrds: endpoint.owning_thrds.remove((t, edp_idx as EndpointIdx)), ..endpoint }),
                ..old_u
            })
        }
    }
}

/// One killed thread, or a kill victim waiting for a reply, write-locked by `thread_id` releases its lowest descriptor holding an endpoint, which holds the last
/// reference of its unlocked endpoint: the descriptor is cleared and the endpoint is released; the kernel chooses the
/// thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_last_descriptor_released(old_u: KernelU, new_u: KernelU, thread_id: LockThreadId) -> bool {
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp.spec_index(t) != old_u.thrd_mp.spec_index(t));
    &&& changed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) ==> {
        let thread = old_u.thrd_mp.spec_index(t);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp.spec_index(t).edp_descriptors.spec_index(j) != thread.edp_descriptors.spec_index(j));
        &&& thread.state is KILLED || thread.state is WAITING_REPLY
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: thread_id })
        &&& dropped.len() == 1
        &&& forall|edp_idx: int| #![trigger dropped.contains(edp_idx)] dropped.contains(edp_idx) ==> {
            &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] 0 <= j < edp_idx ==> thread.edp_descriptors.spec_index(j) is None
            &&& kernel_u_endpoint_released(old_u, new_u, t, edp_idx)
            &&& new_u.thrd_mp == old_u.thrd_mp.insert(t, ThreadU { edp_descriptors: thread.edp_descriptors.update(edp_idx, None), ..thread })
        }
    }
}

/// One killed thread, or a kill victim waiting for a reply, write-locked by `cpu_id` releases its lowest descriptor holding an endpoint, which holds the last
/// reference of its unlocked endpoint, during a process kill: the descriptor is cleared and the endpoint is released, and
/// the killer's process gains the endpoint page's 4K quota; the kernel chooses the thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp.spec_index(t) != old_u.thrd_mp.spec_index(t));
    &&& changed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) ==> {
        let thread = old_u.thrd_mp.spec_index(t);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp.spec_index(t).edp_descriptors.spec_index(j) != thread.edp_descriptors.spec_index(j));
        &&& thread.state is KILLED || thread.state is WAITING_REPLY
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        &&& dropped.len() == 1
        &&& forall|edp_idx: int| #![trigger dropped.contains(edp_idx)] dropped.contains(edp_idx) ==> {
            &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] 0 <= j < edp_idx ==> thread.edp_descriptors.spec_index(j) is None
            &&& kernel_u_endpoint_released_refunding_killer_process(old_u, new_u, t, edp_idx, cpu_id)
            &&& new_u.thrd_mp == old_u.thrd_mp.insert(t, ThreadU { edp_descriptors: thread.edp_descriptors.update(edp_idx, None), ..thread })
        }
    }
}

/// The unlocked caller of one killed thread write-locked by `cpu_id`, waiting for its reply, is scheduled on shard
/// `cpu_id` of its container with `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else
/// ErrorIpcCalleeExited), and the killed thread drops its caller; the kernel chooses
/// the killed thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_caller_woken(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp.spec_index(t).state is WAITING_REPLY && new_u.thrd_mp.spec_index(t).state is SCHEDULED);
    &&& woken.len() == 1
    &&& forall|caller_thrd_ptr: RwLockThreadPtr| #![trigger woken.contains(caller_thrd_ptr)] woken.contains(caller_thrd_ptr) ==> {
        let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
        let thrd_ptr = caller_thread.callee->Some_0;
        let thread = old_u.thrd_mp.spec_index(thrd_ptr);
        let container = old_u.ctn_mp.spec_index(caller_thread.owning_ctn);
        &&& caller_thread.callee is Some
        &&& old_u.thrd_mp.dom().contains(thrd_ptr)
        &&& thread.state is KILLED
        &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        &&& thread.caller == Some(caller_thrd_ptr)
        &&& caller_thread.lock_state is Unlocked
        &&& new_u == (KernelU {
            ctn_mp: old_u.ctn_mp.insert(caller_thread.owning_ctn, ContainerU {
                run_queues: container.run_queues.update(cpu_id as int, container.run_queues.spec_index(cpu_id as int).push(caller_thrd_ptr)), ..container
            }),
            thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_thrd_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller_thread.state)), ..caller_thread
            }),
            ..old_u
        })
    }
}

/// The dead caller of a killed thread that `cpu_id` write-holds, the thread's recorded caller, becomes write-locked by `cpu_id`, and
/// nothing else changes; the kernel chooses the killed thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_dead_caller_locked(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let locked = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp.spec_index(t).lock_state is Unlocked && new_u.thrd_mp.dom().contains(t)
        && new_u.thrd_mp.spec_index(t).lock_state == (LockStateU::WriteLocked { writer: cpu_id }));
    &&& locked.len() == 1
    &&& forall|dead_thrd_ptr: RwLockThreadPtr| #![trigger locked.contains(dead_thrd_ptr)] locked.contains(dead_thrd_ptr) ==> {
        let dead_thread = old_u.thrd_mp.spec_index(dead_thrd_ptr);
        let holder_thrd_ptr = dead_thread.callee->Some_0;
        let holder = old_u.thrd_mp.spec_index(holder_thrd_ptr);
        &&& dead_thread.state is DANGLING
        &&& dead_thread.callee is Some
        &&& old_u.thrd_mp.dom().contains(holder_thrd_ptr)
        &&& holder.state is KILLED
        &&& holder.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        &&& holder.caller == Some(dead_thrd_ptr)
        &&& new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(dead_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..dead_thread }), ..old_u })
    }
}

/// One killed thread write-locked by `cpu_id` drops its dead caller, unlocked or write-locked by `cpu_id`, which is freed
/// (`kernel_u_dead_thread_freed`): the dead
/// thread leaves the thread map and its container's thread set, and its page's 4K quota goes to the killer's process during a
/// process kill when that process's container owns the page, else to the container that owns the page; the kernel chooses the
/// killed thread.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_dead_caller_freed(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_thrd_ptr = cpu.current_thrd;
    let process_kill = killer_thrd_ptr is Some && old_u.thrd_mp.dom().contains(killer_thrd_ptr->Some_0) && old_u.thrd_mp.spec_index(killer_thrd_ptr->Some_0).syscall_progress is Some
        && old_u.thrd_mp.spec_index(killer_thrd_ptr->Some_0).syscall_progress->Some_0 is KillProcess && cpu.current_prc is Some;
    let refund_prc = if process_kill { cpu.current_prc } else { None };
    &&& new_u.thrd_mp.dom().subset_of(old_u.thrd_mp.dom())
    &&& removed.len() == 1
    &&& forall|t: RwLockThreadPtr| #![trigger removed.contains(t)]
        removed.contains(t) ==> {
            let dead = old_u.thrd_mp.spec_index(t);
            let holder_ptr = dead.callee->Some_0;
            let holder = old_u.thrd_mp.spec_index(holder_ptr);
            &&& dead.state is DANGLING
            &&& dead.lock_state is Unlocked || dead.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& dead.callee is Some
            &&& old_u.thrd_mp.dom().contains(holder_ptr)
            &&& holder.state is KILLED
            &&& holder.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& holder.caller == Some(t)
            &&& new_u == kernel_u_dead_thread_freed(KernelU { thrd_mp: old_u.thrd_mp.insert(holder_ptr, ThreadU { caller: None, ..holder }), ..old_u }, t, refund_prc)
        }
}

/// One step of reclaiming write-locked killed threads: releasing a descriptor, waking a caller waiting for a reply,
/// locking or freeing the dead caller of a killed thread, reclaiming a killed dangling thread, or releasing an endpoint with
/// its last descriptor. The dangling-thread and last-descriptor cases each have a variant that credits the killer's process.
/// During a process kill the 4K quota of the container of the killer's process does not change.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_reclaim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_thrd_ptr = cpu.current_thrd;
    let killer_prc_ptr = cpu.current_prc->Some_0;
    let killer_ctn_ptr = old_u.prc_mp.spec_index(killer_prc_ptr).owning_ctn;
    let process_kill = killer_thrd_ptr is Some && old_u.thrd_mp.dom().contains(killer_thrd_ptr->Some_0) && old_u.thrd_mp.spec_index(killer_thrd_ptr->Some_0).syscall_progress is Some
        && old_u.thrd_mp.spec_index(killer_thrd_ptr->Some_0).syscall_progress->Some_0 is KillProcess && cpu.current_prc is Some && old_u.prc_mp.dom().contains(killer_prc_ptr)
        && old_u.ctn_mp.dom().contains(killer_ctn_ptr);
    &&& process_kill ==> new_u.ctn_mp.spec_index(killer_ctn_ptr).quota_4k == old_u.ctn_mp.spec_index(killer_ctn_ptr).quota_4k
    &&& {
        ||| kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_dead_caller_locked(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_dead_caller_freed(old_u, new_u, cpu_id)
        ||| kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id)
        ||| kernel_u_dangling_thread_reclaimed_refunding_killer_process(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id)
        ||| kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(old_u, new_u, cpu_id)
    }
}

/// A killed-thread reclaim step that removes or changes only threads owned by `ctn_ptr`.
#[verifier::opaque]
pub open spec fn kernel_u_killed_thread_reclaim_within_container(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr) -> bool {
    &&& kernel_u_killed_thread_reclaim_step(old_u, new_u, cpu_id)
    &&& forall|t: RwLockThreadPtr| #![trigger old_u.thrd_mp.spec_index(t)]
        old_u.thrd_mp.dom().contains(t) && (!new_u.thrd_mp.dom().contains(t) || new_u.thrd_mp.spec_index(t) != old_u.thrd_mp.spec_index(t)) ==> old_u.thrd_mp.spec_index(t).owning_ctn == ctn_ptr
}

/// One staging-thread quota funds a new thread scheduled on shard `cpu_id`, whose extended registers start in their initial
/// content when `uses_fp` and are absent otherwise, and the staging thread's progress becomes `staging_progress`.
#[verifier::opaque]
pub open spec fn kernel_u_new_thread_changed(
    old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr,
    initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
) -> bool {
    let old_staging = old_u.thrd_mp.spec_index(staging_thrd_ptr);
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let new_thread = new_u.thrd_mp.spec_index(new_thrd_ptr);
    &&& match edp_ptr {
        Some(e) => old_u.edp_mp.dom().contains(e) && new_u.edp_mp == old_u.edp_mp.insert(e, EndpointU {
            owning_thrds: old_u.edp_mp.spec_index(e).owning_thrds.insert((new_thrd_ptr, 0usize)), ..old_u.edp_mp.spec_index(e)
        }),
        None => new_u.edp_mp == old_u.edp_mp,
    }
    &&& new_u.iommu_root_table == old_u.iommu_root_table
    &&& new_u.cpu_tlb == old_u.cpu_tlb
    &&& new_u.iommu_tlb == old_u.iommu_tlb
    &&& new_u.kernel_l4_end == old_u.kernel_l4_end
    &&& new_u.pci_bars == old_u.pci_bars
    &&& new_u.cpu_arr == old_u.cpu_arr
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& new_u.ctn_mp == old_u.ctn_mp.insert(ctn_ptr, ContainerU {
        owned_thrds: container.owned_thrds.insert(new_thrd_ptr),
        run_queues: container.run_queues.update(cpu_id as int, container.run_queues.spec_index(cpu_id as int).push(new_thrd_ptr)),
        ..container
    })
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.thrd_mp.dom().contains(staging_thrd_ptr)
    &&& !old_u.thrd_mp.dom().contains(new_thrd_ptr)
    &&& old_staging.quota_4k > 0
    &&& new_thread == (ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_ctn: ctn_ptr,
        owning_prc: prc_ptr, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        edp_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { edp_ptr } else { None }),
        blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None, regs: initial_regs,
        fp: if uses_fp { Some(fp_init_state()) } else { None }, syscall_progress: None, being_killed: false,
    })
    &&& new_u.thrd_mp == old_u.thrd_mp.insert(staging_thrd_ptr, ThreadU {
        quota_4k: (old_staging.quota_4k as int - 1) as usize, syscall_progress: staging_progress, ..old_staging
    }).insert(new_thrd_ptr, new_thread)
    &&& new_u.prc_mp == old_u.prc_mp.insert(prc_ptr, ProcessU {
        owned_thrds: old_u.prc_mp.spec_index(prc_ptr).owned_thrds.push(new_thrd_ptr), ..old_u.prc_mp.spec_index(prc_ptr)
    })
}

/// Cpu `cpu_id` runs a thread in user mode, so it can enter its trap path at `syscall` or an interrupt gate.
#[verifier::opaque]
pub open spec fn kernel_u_trap_enter_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_arr.spec_index(cpu_id as int).state is Running
    &&& old_u.cpu_arr.spec_index(cpu_id as int).op is User
}

/// Cpu `cpu_id` leaves user mode for its trap path.
#[verifier::opaque]
pub open spec fn kernel_u_trap_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::Trap, ..old_u.cpu_arr.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` runs a thread on its trap path, so it can return to user mode at `sysretq` or `iretq`.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_arr.spec_index(cpu_id as int).state is Running
    &&& old_u.cpu_arr.spec_index(cpu_id as int).op is Trap
}

/// Cpu `cpu_id` returns from its trap path to user mode.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::User, ..old_u.cpu_arr.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` runs a thread on its trap path and a killer marked it, so `restore_frame`, or the return of a step that found
/// the mark, can send it to its idle loop.
#[verifier::opaque]
pub open spec fn kernel_u_trap_divert_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is Trap
    &&& cpu.being_killed
}

/// Cpu `cpu_id` leaves its trap path for its idle loop.
#[verifier::opaque]
pub open spec fn kernel_u_trap_divert_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU { cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::Idle, ..old_u.cpu_arr.spec_index(cpu_id as int) }), ..old_u })
}

/// Cpu `cpu_id` is Running in user mode and runs a thread of the thread map, whose registers user code may write.
#[verifier::opaque]
pub open spec fn kernel_u_regs_written_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is User
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
}

/// The registers of the thread cpu `cpu_id` runs become `regs`.
#[verifier::opaque]
pub open spec fn kernel_u_regs_written_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { regs, ..old_u.thrd_mp.spec_index(thrd_ptr) }), ..old_u })
}

/// Cpu `cpu_id` is Running in user mode and runs a thread of the thread map that uses the extended registers, which user code may write.
#[verifier::opaque]
pub open spec fn kernel_u_fp_regs_written_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is User
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0).fp is Some
}

/// The extended registers of the thread cpu `cpu_id` runs become `fp`.
#[verifier::opaque]
pub open spec fn kernel_u_fp_regs_written_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, fp: FpState) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { fp: Some(fp), ..old_u.thrd_mp.spec_index(thrd_ptr) }), ..old_u })
}

/// Cpu `cpu_id` is Running on its trap path and runs a thread of the thread map, whose syscall return values may be written.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_values_written_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& cpu.op is Trap
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
}

/// The `rax`, `rdx` and `rsi` registers of the thread cpu `cpu_id` runs take the syscall's return values.
#[verifier::opaque]
pub open spec fn kernel_u_trap_return_values_written_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { regs: Registers { rax, rdx, rsi, ..thread.regs }, ..thread }), ..old_u })
}

/// No other live process in this container uses the process's PCID.
pub open spec fn process_sole_live_pcid_holder(u: KernelU, prc_ptr: RwLockProcessPtr) -> bool {
    let process = u.prc_mp.spec_index(prc_ptr);
    forall|p: RwLockProcessPtr| #![trigger u.prc_mp.spec_index(p)]
        u.prc_mp.dom().contains(p) && p != prc_ptr && u.prc_mp.spec_index(p).owning_ctn == process.owning_ctn && !u.prc_mp.spec_index(p).zombie
        ==> u.prc_mp.spec_index(p).pcid != process.pcid
}
} // verus!
