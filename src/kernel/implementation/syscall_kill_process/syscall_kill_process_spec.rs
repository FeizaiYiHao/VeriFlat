use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::kill_container_partial_trace;

verus! {
/// The result of `syscall_kill_process` from the state at entry, in the implementation's check order: a killed process
/// or thread, a child index past the process's children, and a child already being killed. A kill otherwise succeeds.
/// A cpu no longer Running or marked by a killer returns CpuIdle first.
pub open spec fn kill_process_syscall_result(pre: KernelU, cpu_id: CpuId, child_idx: usize) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let process = pre.process_map.spec_index(cpu.current_process->Some_0);
    if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if process.killed { RetValueType::ErrorProcessKilled }
    else if pre.thread_map.spec_index(cpu.current_thread->Some_0).killed { RetValueType::ErrorThreadKilled }
    else if child_idx >= process.children.len() { RetValueType::ErrorInvalidChild }
    else if pre.process_map.spec_index(process.children.spec_index(child_idx as int)).killed { RetValueType::ErrorProcessKilled }
    else { RetValueType::Success }
}

/// The killing thread: the thread running on `cpu_id`.
pub open spec fn kill_killer(u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr { u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0 }

/// The marked process a process kill, or a container kill inside its marked container, works on, and where it stands.
pub open spec fn kill_process_target_and_stage(u: KernelU, cpu_id: CpuId) -> (RwLockProcessPtr, KillStage) {
    match u.thread_map.spec_index(kill_killer(u, cpu_id)).syscall_progress->Some_0 {
        SyscallProgress::KillProcess { process: prc_ptr, stage } => (prc_ptr, stage),
        SyscallProgress::KillContainer { stage: ContainerKillStage::Process { process: prc_ptr, stage }, .. } => (prc_ptr, stage),
        _ => arbitrary(),
    }
}

/// The marked process the kill works on.
pub open spec fn kill_process_target(u: KernelU, cpu_id: CpuId) -> RwLockProcessPtr { kill_process_target_and_stage(u, cpu_id).0 }

/// Where the kill stands at its target.
pub open spec fn kill_process_stage(u: KernelU, cpu_id: CpuId) -> KillStage { kill_process_target_and_stage(u, cpu_id).1 }

/// The killer's progress after moving to `prc_ptr` at `stage`.
pub open spec fn kill_process_progress(prc_ptr: RwLockProcessPtr, stage: KillStage) -> Option<SyscallProgress> { Some(SyscallProgress::KillProcess { process: prc_ptr, stage }) }

/// The killer's progress after moving to `prc_ptr` at `stage`, inside the marked container a container kill records.
pub open spec fn kill_process_progress_at(u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, stage: KillStage) -> Option<SyscallProgress> {
    match u.thread_map.spec_index(kill_killer(u, cpu_id)).syscall_progress->Some_0 {
        SyscallProgress::KillContainer { container: ctn_ptr, .. } => Some(SyscallProgress::KillContainer { container: ctn_ptr, stage: ContainerKillStage::Process { process: prc_ptr, stage } }),
        _ => kill_process_progress(prc_ptr, stage),
    }
}

/// The killer's thread with its progress replaced by the kill at `prc_ptr` in `stage`.
pub open spec fn kill_process_killer_at(u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, stage: KillStage) -> ThreadU {
    ThreadU { syscall_progress: kill_process_progress_at(u, cpu_id, prc_ptr, stage), ..u.thread_map.spec_index(kill_killer(u, cpu_id)) }
}

/// The live cpu runs a live thread of a live process that has no syscall in progress, and the process's child at
/// `child_idx` is live. The cpu, the process, the thread, and that child are unlocked.
#[verifier::opaque]
pub open spec fn kill_process_enter_step_pre(old_u: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let process = old_u.process_map.spec_index(cpu.current_process->Some_0);
    let child_prc_ptr = process.children.spec_index(child_idx as int);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& process.lock_state is Unlocked
    &&& !process.killed
    &&& old_u.thread_map.spec_index(cpu.current_thread->Some_0).lock_state is Unlocked
    &&& child_idx < process.children.len()
    &&& old_u.process_map.dom().contains(child_prc_ptr)
    &&& !old_u.process_map.spec_index(child_prc_ptr).killed
    &&& old_u.process_map.spec_index(child_prc_ptr).lock_state is Unlocked
}

/// Entering write-locks the cpu, which enters its kernel step, the process, and the thread, marks the child at
/// `child_idx` for the kill and write-locks it, and records that the kill walks the child.
#[verifier::opaque]
pub open spec fn kill_process_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_process->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    let child_prc_ptr = old_u.process_map.spec_index(prc_ptr).children.spec_index(child_idx as int);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.process_map.spec_index(prc_ptr) }) .insert(child_prc_ptr,
            ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..old_u.process_map.spec_index(child_prc_ptr) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_process_progress(child_prc_ptr, KillStage::Walk), ..old_u.thread_map.spec_index(thrd_ptr)
        }),
        ..old_u
    })
}

/// Every step after entering runs while the killer holds its cpu, its process, and itself, records a process kill or a
/// container kill working on a process, and holds the marked target of the kill; inside a container kill it also holds
/// the container the kill records. The target lies in the killer's cpu's container or in a container below it.
#[verifier::opaque]
pub open spec fn kill_process_middle_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let killer_thread = old_u.thread_map.spec_index(kill_killer(old_u, cpu_id));
    let progress = killer_thread.syscall_progress->Some_0;
    let target_process = old_u.process_map.spec_index(kill_process_target(old_u, cpu_id));
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_process is Some
    &&& cpu.current_thread is Some
    &&& old_u.process_map.dom().contains(cpu.current_process->Some_0)
    &&& old_u.container_map.dom().contains(old_u.process_map[cpu.current_process->Some_0].owning_container)
    &&& old_u.process_map[cpu.current_process->Some_0].lock_state is WriteLocked
    &&& old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))
    &&& killer_thread.lock_state is WriteLocked
    &&& killer_thread.syscall_progress is Some
    &&& progress is KillProcess || (progress is KillContainer && progress->KillContainer_stage is Process)
    &&& old_u.process_map.dom().contains(kill_process_target(old_u, cpu_id))
    &&& target_process.lock_state is WriteLocked
    &&& target_process.killed
    &&& target_process.owning_container == cpu.owning_container || old_u.container_map.spec_index(target_process.owning_container).uppertree_seq.contains(cpu.owning_container)
    &&& progress is KillContainer ==> old_u.container_map.dom().contains(progress->KillContainer_container)
    &&& progress is KillContainer ==> old_u.container_map.spec_index(progress->KillContainer_container).lock_state is WriteLocked
}

/// The kill descends from its target into the target's first child, unlocked and unmarked, which it marks and
/// write-locks.
#[verifier::opaque]
pub open spec fn kill_process_mark_child_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target_process = old_u.process_map.spec_index(kill_process_target(old_u, cpu_id));
    let child_prc_ptr = target_process.children.spec_index(0);
    let child_process = old_u.process_map.spec_index(child_prc_ptr);
    &&& kill_process_stage(old_u, cpu_id) is Walk
    &&& 0 < target_process.children.len()
    &&& old_u.process_map.dom().contains(child_prc_ptr)
    &&& child_process.lock_state is Unlocked
    &&& !child_process.killed
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(child_prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..child_process }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, child_prc_ptr, KillStage::Walk)),
        ..old_u
    })
}

/// The target without children works on its first thread.
pub open spec fn kill_process_target_has_thread(u: KernelU, cpu_id: CpuId) -> bool {
    let target_process = u.process_map.spec_index(kill_process_target(u, cpu_id));
    &&& kill_process_stage(u, cpu_id) is Walk
    &&& target_process.children.len() == 0
    &&& 0 < target_process.owned_threads.len()
    &&& u.thread_map.dom().contains(target_process.owned_threads.spec_index(0))
}

/// `target_process` with its thread `victim_thrd_ptr` removed and the quota of `victim_thread` absorbed.
pub open spec fn kill_process_absorb_thread(target_process: ProcessU, victim_thrd_ptr: RwLockThreadPtr, victim_thread: ThreadU) -> ProcessU {
    ProcessU {
        owned_threads: target_process.owned_threads.remove_value(victim_thrd_ptr), quota_4k: (target_process.quota_4k + victim_thread.quota_4k) as usize,
        quota_2m: (target_process.quota_2m + victim_thread.quota_2m) as usize, quota_1g: (target_process.quota_1g + victim_thread.quota_1g) as usize, ..target_process
    }
}

/// The target's first thread, waiting for a reply, leaves the target as an unlocked dangling thread: the target absorbs its quota,
/// and the dangling thread keeps its descriptors, its caller, and its callee.
#[verifier::opaque]
pub open spec fn kill_process_make_dangling_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let victim_thrd_ptr = target_process.owned_threads.spec_index(0);
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    &&& kill_process_target_has_thread(old_u, cpu_id)
    &&& victim.state is WAITING_REPLY
    &&& victim.lock_state is Unlocked
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, kill_process_absorb_thread(target_process, victim_thrd_ptr, victim)),
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::DANGLING, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }),
        ..old_u
    })
}

/// The target's first thread, not waiting for a reply, unlocked and without a syscall in progress, is marked for the kill
/// and write-locked, and the kill records it.
#[verifier::opaque]
pub open spec fn kill_process_mark_thread_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let victim_thrd_ptr = old_u.process_map.spec_index(prc_ptr).owned_threads.spec_index(0);
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    &&& kill_process_target_has_thread(old_u, cpu_id)
    &&& !victim.state.is_reply_waiting()
    &&& victim.lock_state is Unlocked
    &&& victim.syscall_progress is None
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..victim }) .insert(kill_killer(old_u, cpu_id),
            kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::Thread { thread: victim_thrd_ptr })),
        ..old_u
    })
}

/// The kill records a marked victim of its target that it write-holds.
pub open spec fn kill_process_victim_marked(u: KernelU, cpu_id: CpuId) -> bool {
    let victim_thrd_ptr = kill_process_stage(u, cpu_id)->Thread_thread;
    &&& kill_process_stage(u, cpu_id) is Thread
    &&& u.thread_map.dom().contains(victim_thrd_ptr)
    &&& u.thread_map.spec_index(victim_thrd_ptr).lock_state is WriteLocked
    &&& u.thread_map.spec_index(victim_thrd_ptr).killed
    &&& u.process_map.spec_index(kill_process_target(u, cpu_id)).owned_threads.contains(victim_thrd_ptr)
}

/// The marked victim scheduled on a shard leaves the shard and becomes killed.
#[verifier::opaque]
pub open spec fn kill_process_kill_scheduled_victim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let victim_thrd_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    let shard = victim.state->SCHEDULED_cpu_id;
    let container = old_u.container_map.spec_index(victim.owning_container);
    &&& kill_process_victim_marked(old_u, cpu_id)
    &&& victim.state is SCHEDULED
    &&& old_u.container_map.dom().contains(victim.owning_container)
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(victim.owning_container, ContainerU {
            scheduler: container.scheduler.update(shard as int, container.scheduler.spec_index(shard as int).remove_value(victim_thrd_ptr)), ..container
        }),
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::KILLED, error_code: None, ..victim }),
        ..old_u
    })
}

/// The marked victim waiting in an unlocked endpoint's queue leaves the queue and becomes killed.
#[verifier::opaque]
pub open spec fn kill_process_kill_waiting_victim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let victim_thrd_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    let edp_ptr = victim.blocking_endpoint_ptr->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& kill_process_victim_marked(old_u, cpu_id)
    &&& victim.state.is_endpoint_waiting()
    &&& victim.blocking_endpoint_ptr is Some
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& new_u == (KernelU {
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.remove_value(victim_thrd_ptr), ..endpoint }),
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::KILLED, blocking_endpoint_ptr: None, ..victim }),
        ..old_u
    })
}

/// Another cpu running the marked victim, unlocked and outside a kernel step, is forced from running to idle without a
/// process or thread, and the victim becomes killed.
#[verifier::opaque]
pub open spec fn kill_process_kill_running_victim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let victim_thrd_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    let remote_cpu_id = victim.state->RUNNING_cpu_id;
    let remote_cpu = old_u.cpu_array.spec_index(remote_cpu_id as int);
    &&& kill_process_victim_marked(old_u, cpu_id)
    &&& victim.state is RUNNING
    &&& index_valid(NUM_CPUS, remote_cpu_id)
    &&& remote_cpu_id != cpu_id
    &&& remote_cpu.lock_state is Unlocked
    &&& !(remote_cpu.op is InStep)
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(remote_cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..remote_cpu }),
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::KILLED, ..victim }),
        ..old_u
    })
}

/// The marked victim, a zombie, which no cpu runs and no queue holds, becomes killed.
#[verifier::opaque]
pub open spec fn kill_process_kill_zombie_victim_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let victim_thrd_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    &&& kill_process_victim_marked(old_u, cpu_id)
    &&& victim.state is ZOMBIE
    &&& new_u == (KernelU { thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::KILLED, ..victim }), ..old_u })
}

/// The killed victim leaves the target, which absorbs its quota, and the kill walks the target again.
#[verifier::opaque]
pub open spec fn kill_process_unlink_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let victim_thrd_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let victim = old_u.thread_map.spec_index(victim_thrd_ptr);
    &&& kill_process_victim_marked(old_u, cpu_id)
    &&& victim.state is KILLED
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, kill_process_absorb_thread(target_process, victim_thrd_ptr, victim)),
        thread_map: old_u.thread_map.insert(victim_thrd_ptr, ThreadU { state: ThreadState::KILLED, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }) .insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::Walk)),
        ..old_u
    })
}

/// The target has neither children nor threads.
pub open spec fn kill_process_target_empty(u: KernelU, cpu_id: CpuId) -> bool {
    let target_process = u.process_map.spec_index(kill_process_target(u, cpu_id));
    &&& target_process.children.len() == 0
    &&& target_process.owned_threads.len() == 0
}

/// The empty live target write-locks its unlocked page table to reclaim it.
#[verifier::opaque]
pub open spec fn kill_process_lock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    &&& kill_process_stage(old_u, cpu_id) is Walk
    &&& kill_process_target_empty(old_u, cpu_id)
    &&& !target_process.zombie
    &&& target_process.pagetable is Some
    &&& target_process.pagetable->Some_0.lock_state is Unlocked
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..target_process.pagetable->Some_0 }), ..target_process }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::Reclaim { flushed: false })),
        ..old_u
    })
}

/// The target's page table is write-locked while the kill reclaims it at `stage`.
pub open spec fn kill_process_reclaim_step_pre(old_u: KernelU, cpu_id: CpuId, stage: KillStage) -> bool {
    let target_process = old_u.process_map.spec_index(kill_process_target(old_u, cpu_id));
    &&& kill_process_stage(old_u, cpu_id) == stage
    &&& target_process.pagetable is Some
    &&& target_process.pagetable->Some_0.lock_state is WriteLocked
}

/// Hiding an L4 entry of the target's page table drops from that table every 4K, 2M and 1G mapping and every window lock
/// under the lowest L4 index that still keys an entry and keeps everything else.
#[verifier::opaque]
pub open spec fn kill_process_hide_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    process_pagetable_lowest_l4_hidden(old_u, new_u, kill_process_target(old_u, cpu_id))
}

/// The flush runs once the target's write-locked page table is emptied (`pagetable_emptied`) and before the flush is recorded.
pub open spec fn kill_process_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    &&& kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Reclaim { flushed: false })
    &&& pagetable_emptied(old_u.process_map.spec_index(kill_process_target(old_u, cpu_id)).pagetable->Some_0)
}

/// The cpu of every TLB entry that changes from `old_u` to `new_u` is inside a kernel step or runs process `prc_ptr`: a flush
/// acts on a cpu whose hardware cr3/pcid word names the target's table, and that word differs from the cpu's recorded one
/// only inside a kernel step of that cpu.
#[verifier::opaque]
pub open spec fn kill_process_tlb_flushed_cpus_in_step_or_running(old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr) -> bool {
    let changed = new_u.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !old_u.cpu_tlb.dom().contains(key) || old_u.cpu_tlb.spec_index(key) != new_u.cpu_tlb.spec_index(key));
    forall|key: (CpuId, Pcid)| #![trigger changed.contains(key)]
        changed.contains(key) ==> old_u.cpu_array.spec_index(key.0 as int).op is InStep || old_u.cpu_array.spec_index(key.0 as int).current_process == Some(prc_ptr)
}

/// A TLB flush step clears one TLB entry for the target's PCID, of a cpu inside a kernel step or running the target.
#[verifier::opaque]
pub open spec fn kill_target_process_tlb_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    &&& kernel_u_cpu_tlb_pcid_flushed(old_u, new_u, old_u.process_map.spec_index(prc_ptr).pcid, None)
    &&& kill_process_tlb_flushed_cpus_in_step_or_running(old_u, new_u, prc_ptr)
}

/// Recording the flush changes only the kill's stage.
#[verifier::opaque]
pub open spec fn kill_process_record_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, kill_process_target(old_u, cpu_id), KillStage::Reclaim { flushed: true })),
        ..old_u
    })
}

/// Once the target's page table is emptied and its IOMMU table, if any, is unlocked, the page table drops every PCI function it
/// holds, each of which becomes unowned; the step write-locks the IOMMU table, if any, detaches those functions from it, and the
/// table drops its DID, whose IOTLB domain alone is emptied (`process_pci_functions_released`).
#[verifier::opaque]
pub open spec fn kill_process_unown_functions_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    &&& target_process.iommu_table is Some ==> target_process.iommu_table->Some_0.lock_state is Unlocked
    &&& pagetable_emptied(target_process.pagetable->Some_0)
    &&& process_pci_functions_released(old_u, new_u, prc_ptr, cpu_id)
}

/// An IOMMU leaf step removes exactly one 4K mapping, the one at the least mapped IOVA, from the target's write-locked IOMMU
/// table and keeps every other entry.
#[verifier::opaque]
pub open spec fn kill_process_iommu_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    process_iommu_leaf_removed(old_u, new_u, kill_process_target(old_u, cpu_id))
}

/// The stage after the target returns its next size of quota from `stage`: its 4K quota once the flush is recorded,
/// then its 2M quota, then its 1G quota. No quota is returned from any other stage.
pub open spec fn kill_process_quota_stage_after(stage: KillStage) -> Option<KillStage> {
    match stage {
        KillStage::Reclaim { flushed: true } => Some(KillStage::Quota { returned: PageSize::SZ4k }),
        KillStage::Quota { returned: PageSize::SZ4k } => Some(KillStage::Quota { returned: PageSize::SZ2m }),
        KillStage::Quota { returned: PageSize::SZ2m } => Some(KillStage::Quota { returned: PageSize::SZ1g }),
        _ => None,
    }
}

/// The target, whose page table keeps no PCI function and whose IOMMU table keeps no 4K mapping, returns the next size of
/// quota after the kill's stage. A process kill returns same-container quota to its caller process; other quota returns to the target's container.
#[verifier::opaque]
pub open spec fn kill_process_return_quota_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let ctn_ptr = target_process.owning_container;
    let container = old_u.container_map.spec_index(ctn_ptr);
    let caller_ptr = old_u.cpu_array[cpu_id as int].current_process->Some_0;
    let caller = old_u.process_map[caller_ptr];
    let to_caller = old_u.thread_map[kill_killer(old_u, cpu_id)].syscall_progress->Some_0 is KillProcess && target_process.owning_container == caller.owning_container;
    let stage = kill_process_stage(old_u, cpu_id);
    let size = kill_process_quota_stage_after(stage)->Some_0->Quota_returned;
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& kill_process_quota_stage_after(stage) is Some
    &&& target_process.iommu_table is Some ==> target_process.iommu_table->Some_0.lock_state is WriteLocked
    &&& target_process.pagetable->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& target_process.iommu_table is Some ==> iommu_table_4k_empty(target_process.iommu_table->Some_0)
    &&& new_u == (KernelU {
        container_map: if to_caller { old_u.container_map } else { old_u.container_map.insert(ctn_ptr, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + target_process.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + target_process.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + target_process.quota_1g) as usize, ..container },
        }) },
        process_map: (if to_caller { old_u.process_map.insert(caller_ptr, match size {
            PageSize::SZ4k => ProcessU { quota_4k: (caller.quota_4k + target_process.quota_4k) as usize, ..caller },
            PageSize::SZ2m => ProcessU { quota_2m: (caller.quota_2m + target_process.quota_2m) as usize, ..caller },
            PageSize::SZ1g => ProcessU { quota_1g: (caller.quota_1g + target_process.quota_1g) as usize, ..caller },
        }) } else { old_u.process_map }).insert(prc_ptr, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..target_process },
            PageSize::SZ2m => ProcessU { quota_2m: 0, ..target_process },
            PageSize::SZ1g => ProcessU { quota_1g: 0, ..target_process },
        }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::Quota { returned: size })),
        ..old_u
    })
}

/// Unlocking the target's reclaimed page table and IOMMU table, once the page table keeps no 4K, 2M or 1G mapping, window
/// lock, or PCI function, and the IOMMU table no 4K mapping, moves the kill to stage `TablesEmptied`.
#[verifier::opaque]
pub open spec fn kill_process_unlock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let pagetable = target_process.pagetable->Some_0;
    &&& target_process.iommu_table is Some ==> target_process.iommu_table->Some_0.lock_state is WriteLocked
    &&& pagetable_emptied(pagetable)
    &&& pagetable.pci_functions == Map::<PciBdf, nat>::empty()
    &&& target_process.iommu_table is Some ==> iommu_table_4k_empty(target_process.iommu_table->Some_0)
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            pagetable: Some(PageTableU { lock_state: LockStateU::Unlocked, ..target_process.pagetable->Some_0 }),
            iommu_table: match target_process.iommu_table { Some(iommu_table) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..iommu_table }), None => None },
            ..target_process
        }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::TablesEmptied)),
        ..old_u
    })
}

/// At stage `TablesEmptied` the target becomes a zombie without a page table or IOMMU table and pushes its PCID onto its container's
/// free PCIDs, and the kill starts retiring it.
#[verifier::opaque]
pub open spec fn kill_process_zombify_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let ctn_ptr = target_process.owning_container;
    let container = old_u.container_map.spec_index(ctn_ptr);
    &&& kill_process_stage(old_u, cpu_id) is TablesEmptied
    &&& !target_process.zombie
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { free_pcids: if process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(target_process.pcid) } else { container.free_pcids }, ..container }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { zombie: true, pagetable: None, iommu_table: None, ..target_process }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, prc_ptr, KillStage::Retire)),
        ..old_u
    })
}

/// An empty target that was already a zombie goes straight to retiring.
#[verifier::opaque]
pub open spec fn kill_process_start_retire_zombie_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target_process = old_u.process_map.spec_index(kill_process_target(old_u, cpu_id));
    &&& kill_process_stage(old_u, cpu_id) is Walk
    &&& kill_process_target_empty(old_u, cpu_id)
    &&& target_process.zombie
    &&& new_u == (KernelU { thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, kill_process_target(old_u, cpu_id), KillStage::Retire)), ..old_u })
}

/// Retiring the empty zombie target removes it from the process map, from its parent's children, from every
/// ancestor's subtree, and from its container's processes, raises its container's 4K quota by an amount left open,
/// and the kill walks the parent again.
#[verifier::opaque]
pub open spec fn kill_process_retire_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let target_process = old_u.process_map.spec_index(prc_ptr);
    let parent_prc_ptr = target_process.parent->Some_0;
    let ctn_ptr = target_process.owning_container;
    let container = old_u.container_map.spec_index(ctn_ptr);
    let caller_ptr = old_u.cpu_array[cpu_id as int].current_process->Some_0;
    let caller = old_u.process_map[caller_ptr];
    let to_caller = old_u.thread_map[kill_killer(old_u, cpu_id)].syscall_progress->Some_0 is KillProcess && target_process.owning_container == caller.owning_container;
    let quota_4k = if to_caller { new_u.process_map[caller_ptr].quota_4k } else { new_u.container_map.spec_index(ctn_ptr).quota_4k };
    &&& kill_process_stage(old_u, cpu_id) is Retire
    &&& kill_process_target_empty(old_u, cpu_id)
    &&& target_process.zombie
    &&& target_process.parent is Some
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& (if to_caller { caller.quota_4k } else { container.quota_4k }) < quota_4k
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { owned_processes: container.owned_processes.remove(prc_ptr), quota_4k: if to_caller { container.quota_4k } else { quota_4k }, ..container }),
        process_map: Map::new(old_u.process_map.dom().remove(prc_ptr), |p: RwLockProcessPtr| {
            let process = if to_caller && p == caller_ptr { ProcessU { quota_4k, ..old_u.process_map[p] } } else { old_u.process_map[p] };
            if target_process.uppertree_seq.contains(p) {
                ProcessU { children: if p == parent_prc_ptr { process.children.remove_value(prc_ptr) } else { process.children }, subtree_set: process.subtree_set.remove(prc_ptr), ..process }
            } else { process }
        }),
        thread_map: old_u.thread_map.insert(kill_killer(old_u, cpu_id), kill_process_killer_at(old_u, cpu_id, parent_prc_ptr, KillStage::Walk)),
        ..old_u
    })
}

/// A refund, once the flush is recorded or while the target retires, grows process or container quota. A process kill preserves its
/// caller's container quota: direct quota goes to the caller process, while indirect quota may return to an ancestor container.
/// A container kill keeps the target-container and ancestor refund behavior.
#[verifier::opaque]
pub open spec fn kill_process_refund_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = old_u.process_map.spec_index(kill_process_target(old_u, cpu_id)).owning_container;
    let caller_ctn = old_u.process_map[old_u.cpu_array[cpu_id as int].current_process->Some_0].owning_container;
    let process_kill = old_u.thread_map[kill_killer(old_u, cpu_id)].syscall_progress->Some_0 is KillProcess;
    &&& kill_process_stage(old_u, cpu_id) == (KillStage::Reclaim { flushed: true }) || kill_process_stage(old_u, cpu_id) is Retire
    &&& process_kill ==> new_u.container_map[caller_ctn] == old_u.container_map[caller_ctn]
    &&& (old_u.thread_map[kill_killer(old_u, cpu_id)].syscall_progress->Some_0 is KillProcess
        && ctn_ptr == old_u.process_map[old_u.cpu_array[cpu_id as int].current_process->Some_0].owning_container
        && (kernel_u_process_quota_increased(old_u, new_u, old_u.cpu_array[cpu_id as int].current_process->Some_0, PageSize::SZ4k)
            || kernel_u_process_quota_increased(old_u, new_u, old_u.cpu_array[cpu_id as int].current_process->Some_0, PageSize::SZ2m)
            || kernel_u_process_quota_increased(old_u, new_u, old_u.cpu_array[cpu_id as int].current_process->Some_0, PageSize::SZ1g)))
        || kernel_u_container_quota_4k_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_2m_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_1g_increased(old_u, new_u, ctn_ptr)
}

/// A step between entering and finishing: descending into a child, turning a thread waiting for a reply into a dangling thread,
/// marking a thread, killing a marked victim that is scheduled, waiting on an endpoint, running on another cpu, or a zombie,
/// unlinking the killed victim, reclaiming killed threads of the target's container, and, for an empty target, locking its page
/// table, hiding its lowest L4 entry, flushing one cpu's TLB for its PCID (a cpu inside a kernel step or running the target),
/// recording the flush, releasing its PCI functions and locking its IOMMU table, removing one IOMMU 4K leaf, refunding quota of
/// freed pages to the target's container or one of its ancestors, returning one size of its quota, unlocking its tables, making it
/// a zombie, moving an already-zombie target to retiring, or retiring it.
pub open spec fn kill_process_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let old_u = step.old_u;
    let new_u = step.new_u;
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let flushed = KillStage::Reclaim { flushed: true };
    &&& kill_process_middle_step_pre(old_u, cpu_id)
    &&& {
        ||| kill_process_mark_child_step(old_u, new_u, cpu_id)
        ||| kill_process_make_dangling_step(old_u, new_u, cpu_id)
        ||| kill_process_mark_thread_step(old_u, new_u, cpu_id)
        ||| kill_process_kill_scheduled_victim_step(old_u, new_u, cpu_id)
        ||| kill_process_kill_waiting_victim_step(old_u, new_u, cpu_id)
        ||| kill_process_kill_running_victim_step(old_u, new_u, cpu_id)
        ||| kill_process_kill_zombie_victim_step(old_u, new_u, cpu_id)
        ||| kill_process_unlink_step(old_u, new_u, cpu_id)
        ||| killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map.spec_index(prc_ptr).owning_container)
        ||| kill_process_lock_table_step(old_u, new_u, cpu_id)
        ||| kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Reclaim { flushed: false }) && kill_process_hide_table_step(old_u, new_u, cpu_id)
        ||| kill_process_flush_step_pre(old_u, cpu_id) && kill_target_process_tlb_flush_step(old_u, new_u, cpu_id)
        ||| kill_process_flush_step_pre(old_u, cpu_id) && kill_process_record_flush_step(old_u, new_u, cpu_id)
        ||| kill_process_reclaim_step_pre(old_u, cpu_id, flushed) && kill_process_unown_functions_step(old_u, new_u, cpu_id)
        ||| kill_process_reclaim_step_pre(old_u, cpu_id, flushed) && kill_process_iommu_leaf_step(old_u, new_u, cpu_id)
        ||| kill_process_refund_step(old_u, new_u, cpu_id)
        ||| kill_process_reclaim_step_pre(old_u, cpu_id, kill_process_stage(old_u, cpu_id)) && kill_process_return_quota_step(old_u, new_u, cpu_id)
        ||| kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Quota { returned: PageSize::SZ1g }) && kill_process_unlock_table_step(old_u, new_u, cpu_id)
        ||| kill_process_zombify_step(old_u, new_u, cpu_id)
        ||| kill_process_start_retire_zombie_step(old_u, new_u, cpu_id)
        ||| kill_process_retire_step(old_u, new_u, cpu_id)
    }
}

/// Finishing runs once the kill walks the killer's own process again: the killer holds its cpu, its process, and
/// itself.
#[verifier::opaque]
pub open spec fn kill_process_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_process->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_process is Some
    &&& cpu.current_thread is Some
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.process_map.spec_index(prc_ptr).lock_state is WriteLocked
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& old_u.thread_map.spec_index(thrd_ptr).lock_state is WriteLocked
    &&& old_u.thread_map.spec_index(thrd_ptr).syscall_progress == kill_process_progress(prc_ptr, KillStage::Walk)
}

/// Finishing clears the kill's progress and unlocks the killer's thread, process, and cpu, which leaves its kernel step.
#[verifier::opaque]
pub open spec fn kill_process_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_process->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..old_u.process_map.spec_index(prc_ptr) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..old_u.thread_map.spec_index(thrd_ptr) }),
        ..old_u
    })
}

/// The partial trace before finishing: one enter step from `pre` followed by middle steps.
#[verifier::opaque]
pub open spec fn kill_process_partial_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    &&& 1 <= trace.len()
    &&& trace.spec_index(0).old_u == pre
    &&& kill_process_enter_step_pre(pre, cpu_id, child_idx)
    &&& kill_process_enter_step(pre, trace.spec_index(0).new_u, cpu_id, child_idx)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() ==> kill_process_middle_step(trace.spec_index(j), cpu_id)
}

/// The kill a partial trace belongs to: `syscall_kill_process` or `syscall_kill_container` of the child at
/// `child_index`.
pub ghost enum KillCall { Process { child_index: usize }, Container { child_index: usize } }

/// The partial trace before finishing of the kill `call`.
#[verifier::opaque]
pub open spec fn kill_partial_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, call: KillCall) -> bool {
    match call {
        KillCall::Process { child_index } => kill_process_partial_trace(trace, pre, cpu_id, child_index),
        KillCall::Container { child_index } => kill_container_partial_trace(trace, pre, cpu_id, child_index),
    }
}

/// Complete trace of the call: on a kill, the partial trace followed by the exit step; a stutter otherwise.
#[verifier::opaque]
pub open spec fn kill_process_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize, success: bool) -> bool {
    if success {
        // enter + middle steps + finish
        let last = trace.last();
        &&& 2 <= trace.len()
        &&& kill_process_partial_trace(trace.drop_last(), pre, cpu_id, child_idx)
        &&& last.new_u == post
        &&& kill_process_exit_step_pre(last.old_u, cpu_id)
        &&& kill_process_exit_step(last.old_u, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

pub open spec fn kill_process_syscall_post(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, child_index: usize, ret: RetValueType) -> bool {
    &&& ret == kill_process_syscall_result(pre, cpu_id, child_index)
    &&& kill_process_syscall_trace(trace, pre, post, cpu_id, child_index, ret is Success)
}
} // verus!
