use vstd::prelude::*;
use crate::*;

verus! {
/// The exit of the thread running on `cpu_id` is refused because a killer is reclaiming it: its process is its container's root process,
/// of depth 0, and the container is killed, or its process is another one and is killed.
pub open spec fn thread_exit_refused(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_array.spec_index(cpu_id as int);
    let process = u.process_map.spec_index(cpu.current_process->Some_0);
    if process.depth == 0 { u.container_map.spec_index(cpu.owning_container).killed } else { process.killed }
}

/// The result of `syscall_thread_exit` from the state at entry. A cpu no longer Running or marked by a killer, or an exit that is not
/// refused, returns CpuIdle. A refused thread its killer has already marked returns ErrorThreadKilled and stays on its cpu; any other
/// refused thread becomes a zombie and returns ErrorContainerKilled for its container's root process, else ErrorProcessKilled.
pub open spec fn thread_exit_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    if !(cpu.state is Running) || cpu.killed || !thread_exit_refused(pre, cpu_id) { RetValueType::CpuIdle }
    else if pre.thread_map.spec_index(cpu.current_thread->Some_0).killed { RetValueType::ErrorThreadKilled }
    else if pre.process_map.spec_index(cpu.current_process->Some_0).depth == 0 { RetValueType::ErrorContainerKilled }
    else { RetValueType::ErrorProcessKilled }
}

/// The cpu runs a live thread of a live process, and the thread has no syscall in progress. A caller the thread serves is live and
/// waits for its reply, or is the dangling thread of a killed caller. The cpu, the process, the thread, and its caller are unlocked,
/// and so is the thread's container, which is live, when the process is its root process, of depth 0.
#[verifier::opaque]
pub open spec fn thread_exit_enter_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let prc_ptr = cpu.current_process->Some_0;
    let process = old_u.process_map.spec_index(prc_ptr);
    let root = process.depth == 0;
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let caller = old_u.thread_map.spec_index(thread.caller->Some_0);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& root ==> old_u.container_map.spec_index(ctn_ptr).lock_state is Unlocked
    &&& root ==> !old_u.container_map.spec_index(ctn_ptr).killed
    &&& process.lock_state is Unlocked
    &&& !process.killed
    &&& thread.lock_state is Unlocked
    &&& thread.owning_container == ctn_ptr
    &&& thread.caller is Some ==> {
        &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
        &&& caller.lock_state is Unlocked
        &&& !caller.killed
        &&& caller.state.is_reply_waiting()
    }
}

/// Entering write-locks the cpu, the process, the thread, and, when the process is its container's root process, of depth 0, the
/// container; wakes the caller the thread serves on shard `cpu_id` of the caller's container with `callee_exited_result` of its state
/// (EndThread for a caller blocked by the page-fault entry, else ErrorIpcCalleeExited) or takes over the dangling thread of a killed
/// caller as a write-locked killed thread without a callee, drops the thread's caller, and records an exit that has released no
/// descriptor.
#[verifier::opaque]
pub open spec fn thread_exit_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let prc_ptr = cpu.current_process->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    let process = old_u.process_map.spec_index(prc_ptr);
    let locked = KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        container_map: if process.depth == 0 {
            old_u.container_map.insert(ctn_ptr, ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, lock_process_owner: Some(LockOwnerId::Some(process.depth)), ..old_u.container_map.spec_index(ctn_ptr)
            })
        } else { old_u.container_map },
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thread_map.spec_index(thrd_ptr) }),
        ..old_u
    };
    let woken = match old_u.thread_map.spec_index(thrd_ptr).caller {
        Some(caller_thrd_ptr) => {
            let caller = locked.thread_map.spec_index(caller_thrd_ptr);
            if caller.state is DANGLING {
                KernelU {
                    thread_map: locked.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..locked.thread_map.spec_index(thrd_ptr) }).insert(caller_thrd_ptr, ThreadU {
                        state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller
                    }),
                    ..locked
                }
            } else {
                let caller_ctn_ptr = caller.owning_container;
                let scheduler = locked.container_map.spec_index(caller_ctn_ptr).scheduler;
                KernelU {
                    container_map: locked.container_map.insert(caller_ctn_ptr, ContainerU {
                        scheduler: scheduler.update(cpu_id as int, scheduler.spec_index(cpu_id as int).push(caller_thrd_ptr)), ..locked.container_map.spec_index(caller_ctn_ptr)
                    }),
                    thread_map: locked.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..locked.thread_map.spec_index(thrd_ptr) }).insert(caller_thrd_ptr, ThreadU {
                        state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
                    }),
                    ..locked
                }
            }
        },
        None => locked,
    };
    new_u == (KernelU { thread_map: woken.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..woken.thread_map.spec_index(thrd_ptr) }), ..woken })
}

/// Dropping a descriptor runs while the running thread records an exit and holds the cpu, its process, itself, and, when the process
/// is its container's root process, of depth 0, the container.
#[verifier::opaque]
pub open spec fn thread_exit_drop_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let prc_ptr = cpu.current_process->Some_0;
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_process is Some
    &&& cpu.current_thread is Some
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& old_u.process_map.spec_index(prc_ptr).depth == 0 ==> old_u.container_map.spec_index(ctn_ptr).lock_state is WriteLocked
    &&& old_u.process_map.spec_index(prc_ptr).lock_state is WriteLocked
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is ThreadExit
}

/// The running thread releases its first descriptor at or after its recorded position: the descriptor is cleared, its
/// unlocked endpoint, still held elsewhere, drops the reference, and the thread records the position after it.
#[verifier::opaque]
pub open spec fn thread_exit_drop_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let next = thread.syscall_progress->Some_0->ThreadExit_next;
    let edp_idx = (new_u.thread_map.spec_index(thrd_ptr).syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    let edp_ptr = thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    &&& next <= edp_idx < MAX_NUM_ENDPOINT_DESCRIPTORS
    &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] next <= j < edp_idx ==> thread.endpoint_descriptors.spec_index(j) is None
    &&& thread.endpoint_descriptors.spec_index(edp_idx as int) is Some
    &&& old_u.endpoint_map.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_threads.len() > 1
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            endpoint_descriptors: thread.endpoint_descriptors.update(edp_idx as int, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (edp_idx + 1) as EndpointIdx }), ..thread
        }),
        endpoint_map: old_u.endpoint_map.insert(edp_ptr, EndpointU { owning_threads: endpoint.owning_threads.remove((thrd_ptr, edp_idx)), ..endpoint }),
        ..old_u
    })
}

/// The running thread releases its first descriptor at or after its recorded position, which holds the last reference of
/// its unlocked endpoint: the descriptor is cleared, the endpoint is released, and the thread records the position after it.
#[verifier::opaque]
pub open spec fn thread_exit_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let next = thread.syscall_progress->Some_0->ThreadExit_next;
    let edp_idx = (new_u.thread_map.spec_index(thrd_ptr).syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    &&& next <= edp_idx < MAX_NUM_ENDPOINT_DESCRIPTORS
    &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] next <= j < edp_idx ==> thread.endpoint_descriptors.spec_index(j) is None
    &&& kernel_u_endpoint_released(old_u, new_u, thrd_ptr, edp_idx as int)
    &&& new_u.thread_map == old_u.thread_map.insert(thrd_ptr, ThreadU {
        endpoint_descriptors: thread.endpoint_descriptors.update(edp_idx as int, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (edp_idx + 1) as EndpointIdx }), ..thread
    })
}

/// Reclaiming starts once the running thread, its process's last thread, has released every descriptor and has no caller: the cpu,
/// the process, the thread, and, for the container's root process, the container are write-locked and the process's page table is
/// unlocked.
#[verifier::opaque]
pub open spec fn thread_exit_lock_table_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is ThreadExit
    &&& thread.caller is None
    &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.endpoint_descriptors.spec_index(j) is None
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& process.lock_state is WriteLocked
    &&& process.owned_threads.len() == 1
    &&& process.pagetable is Some
    &&& process.pagetable->Some_0.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.depth == 0 ==> old_u.container_map.spec_index(thread.owning_container).lock_state is WriteLocked
}

/// Locking the process's page table starts reclaiming and the thread records that nothing is flushed yet.
#[verifier::opaque]
pub open spec fn thread_exit_lock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: false }), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.pagetable->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// Reclaiming runs while the cpu, the process with its page table, the running thread, and, for the container's root process, the
/// container are write-locked and the thread records `progress`.
#[verifier::opaque]
pub open spec fn thread_exit_reclaim_step_pre(old_u: KernelU, cpu_id: CpuId, progress: SyscallProgress) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    &&& thread_pagetable_op_locked(old_u, cpu_id)
    &&& process.lock_state is WriteLocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.depth == 0 ==> old_u.container_map.spec_index(thread.owning_container).lock_state is WriteLocked
    &&& process.pagetable->Some_0.lock_state is WriteLocked
    &&& thread.syscall_progress == Some(progress)
}

/// An IOMMU leaf step removes exactly one 4K mapping from the process's write-locked IOMMU table and keeps every other
/// entry; it is the least mapped IOVA.
#[verifier::opaque]
pub open spec fn thread_exit_iommu_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    process_iommu_leaf_removed(old_u, new_u, old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_proc)
}

/// The flush runs before it is recorded, once hiding every user root entry has left the process's page table without any
/// 4K, 2M or 1G mapping and without any window lock.
#[verifier::opaque]
pub open spec fn thread_exit_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let table = old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false })
    &&& table.mapping_4k == Map::<VAddr, MapEntry>::empty() && table.mapping_2m == Map::<VAddr, MapEntry>::empty() && table.mapping_1g == Map::<VAddr, MapEntry>::empty()
    &&& table.pagetable_window_locks == Map::<WindowVa, LockStateU>::empty()
}

/// A TLB flush step read-locks the cpu set of the thread's container, which no cpu write-holds, or keeps it read-locked,
/// and clears at most one TLB entry for the process's PCID.
#[verifier::opaque]
pub open spec fn thread_exit_tlb_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let container = old_u.container_map.spec_index(thread.owning_container);
    let locked = KernelU {
        container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }),
        ..old_u
    };
    &&& !(container.cpu_set_lock is WriteLocked)
    &&& new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, new_u, old_u.process_map.spec_index(thread.owning_proc).pcid, Some(thread.owning_container))
}

/// Recording the flush changes the thread's progress and releases this cpu's read hold on the cpu set of the thread's
/// container.
#[verifier::opaque]
pub open spec fn thread_exit_flushed_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let ctn_ptr = old_u.thread_map.spec_index(thrd_ptr).owning_container;
    let cpu_set_lock = old_u.container_map.spec_index(ctn_ptr).cpu_set_lock;
    &&& cpu_set_lock.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: true }), ..old_u.thread_map.spec_index(thrd_ptr) }),
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { cpu_set_lock: cpu_set_lock.without_reader(cpu_id), ..old_u.container_map.spec_index(ctn_ptr) }),
        ..old_u
    })
}

/// Unowning runs after the flush is recorded, once the page table has no 4K, 2M or 1G mapping and no window lock, while the
/// process's IOMMU table, if any, is unlocked.
#[verifier::opaque]
pub open spec fn thread_exit_unown_functions_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true })
    &&& process.iommu_table is Some ==> process.iommu_table->Some_0.lock_state is Unlocked
    &&& pagetable.mapping_4k == Map::<VAddr, MapEntry>::empty() && pagetable.mapping_2m == Map::<VAddr, MapEntry>::empty() && pagetable.mapping_1g == Map::<VAddr, MapEntry>::empty()
    &&& pagetable.pagetable_window_locks == Map::<WindowVa, LockStateU>::empty()
}

/// The process gives up its PCI functions: a process with an IOMMU table write-locks it, every function of its page
/// table's array is detached, the table drops its DID, and the IOTLB domain of that DID, if any, is emptied; then every
/// function of the array becomes unowned and the array is emptied.
#[verifier::opaque]
pub open spec fn thread_exit_unown_functions_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    process_pci_functions_released(old_u, new_u, old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_proc, cpu_id)
}

/// The progress a thread records after returning its next size of quota from `progress`: the 4K quota follows the
/// recorded flush, then the 2M and the 1G quota; nothing follows any other progress.
pub open spec fn thread_exit_quota_progress_after(progress: SyscallProgress) -> Option<SyscallProgress> {
    match progress {
        SyscallProgress::ThreadExitReclaim { flushed } => if flushed { Some(SyscallProgress::ThreadExitQuota { returned: PageSize::SZ4k }) } else { None },
        SyscallProgress::ThreadExitQuota { returned } => match returned {
            PageSize::SZ4k => Some(SyscallProgress::ThreadExitQuota { returned: PageSize::SZ2m }),
            PageSize::SZ2m => Some(SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g }),
            PageSize::SZ1g => None,
        },
        _ => None,
    }
}

/// Returning one size of quota runs after the flush is recorded, while the reclaiming locks are held, the process's page
/// table keeps no PCI function, its IOMMU table keeps no 4K mapping, and some quota size is left to return.
#[verifier::opaque]
pub open spec fn thread_exit_quota_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = thread.syscall_progress->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, progress)
    &&& thread_exit_quota_progress_after(progress) is Some
    &&& process.pagetable->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& process.iommu_table is Some ==> iommu_table_4k_empty(process.iommu_table->Some_0)
}

/// The thread returns the next size of quota after its progress, named by its new progress: the whole quota of that size
/// of the thread and of its process moves to their container.
#[verifier::opaque]
pub open spec fn thread_exit_quota_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let container = old_u.container_map.spec_index(thread.owning_container);
    let progress = new_u.thread_map.spec_index(thrd_ptr).syscall_progress;
    let size = progress->Some_0->ThreadExitQuota_returned;
    &&& thread.syscall_progress is Some
    &&& progress is Some
    &&& progress == thread_exit_quota_progress_after(thread.syscall_progress->Some_0)
    &&& new_u == (KernelU {
        container_map: old_u.container_map.insert(thread.owning_container, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k + thread.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m + thread.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g + thread.quota_1g) as usize, ..container },
        }),
        process_map: old_u.process_map.insert(thread.owning_proc, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
            PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
            PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, match size {
            PageSize::SZ4k => ThreadU { quota_4k: 0, syscall_progress: progress, ..thread },
            PageSize::SZ2m => ThreadU { quota_2m: 0, syscall_progress: progress, ..thread },
            PageSize::SZ1g => ThreadU { quota_1g: 0, syscall_progress: progress, ..thread },
        }),
        ..old_u
    })
}

/// Reclaiming ends once every quota size is returned, the locked page table keeps no 4K, 2M or 1G mapping, no window
/// lock and no PCI function, and the locked IOMMU table keeps no 4K mapping.
#[verifier::opaque]
pub open spec fn thread_exit_unlock_table_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let table = process.pagetable->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g })
    &&& table.mapping_4k == Map::<VAddr, MapEntry>::empty() && table.mapping_2m == Map::<VAddr, MapEntry>::empty() && table.mapping_1g == Map::<VAddr, MapEntry>::empty()
    &&& table.pagetable_window_locks == Map::<WindowVa, LockStateU>::empty()
    &&& table.pci_functions == Map::<PciBdf, nat>::empty()
    &&& process.iommu_table is Some ==> iommu_table_4k_empty(process.iommu_table->Some_0)
}

/// Unlocking the reclaimed page table and IOMMU table leaves the thread ready to make its process a zombie.
#[verifier::opaque]
pub open spec fn thread_exit_unlock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitTablesEmptied), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.pagetable->Some_0 }),
            iommu_table: match process.iommu_table { Some(iommu_table) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..iommu_table }), None => None },
            ..process
        }),
        ..old_u
    })
}

/// A refund grows the 4K, 2M, or 1G quota of the running thread's container or of one of its ancestors and changes nothing else;
/// refunds happen after the flush, when the page table holds no window lock.
#[verifier::opaque]
pub open spec fn thread_exit_refund_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_container;
    kernel_u_container_quota_4k_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_2m_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_1g_increased(old_u, new_u, ctn_ptr)
}

/// A step between entering and finishing: reclaiming the dangling thread of a killed caller and the killed callers it takes over,
/// changing or removing only threads of the exiting thread's container, releasing a descriptor, releasing an endpoint with
/// its last descriptor, or, for a process's last thread, locking the process's page table, hiding one root entry of the page
/// table, flushing one cpu's TLB for the process's PCID, recording the flush, giving up the process's PCI functions,
/// removing one IOMMU 4K leaf, refunding 4K quota to the thread's container chain, returning one size of quota, unlocking
/// the tables, or write-locking the container's PCID allocator.
pub open spec fn thread_exit_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let old_u = step.old_u;
    let new_u = step.new_u;
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let flushed = SyscallProgress::ThreadExitReclaim { flushed: true };
    ||| thread_exit_drop_step_pre(old_u, cpu_id) && killed_thread_reclaim_within_container(old_u, new_u, cpu_id, thread.owning_container)
    ||| thread_exit_drop_step_pre(old_u, cpu_id) && thread_exit_drop_step(old_u, new_u, cpu_id)
    ||| thread_exit_drop_step_pre(old_u, cpu_id) && thread_exit_release_step(old_u, new_u, cpu_id)
    ||| thread_exit_lock_table_step_pre(old_u, cpu_id) && thread_exit_lock_table_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }) && process_pagetable_lowest_l4_hidden(old_u, new_u, thread.owning_proc)
    ||| thread_exit_flush_step_pre(old_u, cpu_id) && thread_exit_tlb_flush_step(old_u, new_u, cpu_id)
    ||| thread_exit_flush_step_pre(old_u, cpu_id) && thread_exit_flushed_step(old_u, new_u, cpu_id)
    ||| thread_exit_unown_functions_step_pre(old_u, cpu_id) && thread_exit_unown_functions_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, flushed) && thread_exit_iommu_leaf_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, flushed) && thread_exit_refund_step(old_u, new_u, cpu_id)
    ||| thread_exit_quota_step_pre(old_u, cpu_id) && thread_exit_quota_step(old_u, new_u, cpu_id)
    ||| thread_exit_unlock_table_step_pre(old_u, cpu_id) && thread_exit_unlock_table_step(old_u, new_u, cpu_id)
    ||| thread_exit_lock_pcid_allocator_step_pre(old_u, cpu_id) && thread_exit_lock_pcid_allocator_step(old_u, new_u, cpu_id)
}

/// The process's last thread, ready to finish, write-locks its container's PCID allocator before a step that the code
/// records while it holds that allocator.
#[verifier::opaque]
pub open spec fn thread_exit_lock_pcid_allocator_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    &&& thread_exit_finish_step_pre(old_u, cpu_id)
    &&& old_u.process_map.spec_index(cpu.current_process->Some_0).owned_threads.len() == 1
    &&& old_u.container_map.spec_index(cpu.owning_container).pcid_allocator_lock is Unlocked
}

/// The running thread write-locks its container's PCID allocator; nothing else changes.
#[verifier::opaque]
pub open spec fn thread_exit_lock_pcid_allocator_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = old_u.cpu_array.spec_index(cpu_id as int).owning_container;
    new_u == (KernelU {
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { pcid_allocator_lock: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.container_map.spec_index(ctn_ptr) }),
        ..old_u
    })
}

/// Finishing runs while the running thread records an exit with every descriptor released and no caller, and holds the cpu, its
/// process, itself, and, for the container's root process, the container. A thread with siblings finishes right after its descriptors; a
/// process's last thread finishes after reclaiming, when neither it nor its process keeps any quota, with its
/// container's PCID allocator free or write-held by this cpu.
#[verifier::opaque]
pub open spec fn thread_exit_finish_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let prc_ptr = cpu.current_process->Some_0;
    let container = old_u.container_map.spec_index(ctn_ptr);
    let process = old_u.process_map.spec_index(prc_ptr);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_process is Some
    &&& cpu.current_thread is Some
    &&& old_u.container_map.dom().contains(ctn_ptr)
    &&& process.depth == 0 ==> container.lock_state is WriteLocked
    &&& old_u.process_map.dom().contains(prc_ptr)
    &&& process.lock_state is WriteLocked
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.caller is None
    &&& forall|j: int| #![trigger thread.endpoint_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.endpoint_descriptors.spec_index(j) is None
    &&& if process.owned_threads.len() == 1 {
        &&& thread.syscall_progress->Some_0 == SyscallProgress::ThreadExitTablesEmptied
        &&& container.pcid_allocator_lock is Unlocked || container.pcid_allocator_lock == (LockStateU::WriteLocked { writer: cpu_id })
        &&& process.quota_4k == 0
        &&& process.quota_2m == 0
        &&& process.quota_1g == 0
        &&& thread.quota_4k == 0
        &&& thread.quota_2m == 0
        &&& thread.quota_1g == 0
    } else { thread.syscall_progress->Some_0 is ThreadExit }
}

/// The running thread leaves the kernel and its cpu goes idle: its process absorbs its quota and becomes a zombie without threads, a
/// zombie root process makes its container a zombie, the container owning the thread's page regains one 4K quota, at most the cpu's
/// kernel TLB entry is flushed, and the cpu, the process, for the root process of depth 0 the container, and for the last thread the
/// container's PCID allocator are released.
#[verifier::opaque]
pub open spec fn thread_exit_finish_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_container;
    let prc_ptr = cpu.current_process->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    let container = old_u.container_map.spec_index(ctn_ptr);
    let process = old_u.process_map.spec_index(prc_ptr);
    let zombie = process.owned_threads.remove_value(thrd_ptr).len() == 0;
    let pcid_allocator_lock = if zombie { LockStateU::Unlocked } else { container.pcid_allocator_lock };
    let released = if process.depth == 0 {
        ContainerU { lock_state: LockStateU::Unlocked, lock_process_owner: None, pcid_allocator_lock, ..container }
    } else { ContainerU { pcid_allocator_lock, ..container } };
    let unlocked = KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        container_map: old_u.container_map.insert(ctn_ptr, released),
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..old_u
    };
    ||| kernel_u_thread_exit_changed(unlocked, new_u, cpu_id, thrd_ptr, false)
    ||| kernel_u_thread_exit_changed(unlocked, new_u, cpu_id, thrd_ptr, true)
}

/// A refused exit: the cpu runs an unmarked thread with no syscall in progress, the cpu and the thread are unlocked, and the exit is
/// refused.
#[verifier::opaque]
pub open spec fn thread_exit_zombie_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(cpu.owning_container)
    &&& thread_exit_refused(old_u, cpu_id)
}

/// The refused thread becomes a zombie and the cpu goes idle. The zombie is on no cpu, no run queue and no endpoint queue, keeps its
/// descriptors, its caller, its quota, its page, and its places in its process's thread list and its container's thread set, and only a
/// killer reclaims it. The cpu's default-PCID TLB entry is flushed when the cpu's default-PCID needflush cell is set and kept otherwise;
/// U does not project that cell, so both outcomes are allowed.
#[verifier::opaque]
pub open spec fn thread_exit_zombie_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let zombie = KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..cpu }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, ..old_u.thread_map.spec_index(thrd_ptr) }),
        ..old_u
    };
    ||| new_u == zombie
    ||| new_u == (KernelU {
        cpu_tlb: zombie.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }), ..zombie
    })
}

/// The partial trace before finishing: one enter step from `pre` followed by middle steps.
#[verifier::opaque]
pub open spec fn thread_exit_partial_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId) -> bool {
    // the enter step, then any middle steps
    &&& 1 <= trace.len()
    &&& trace.spec_index(0).old_u == pre
    &&& thread_exit_enter_step_pre(pre, cpu_id)
    &&& thread_exit_enter_step(pre, trace.spec_index(0).new_u, cpu_id)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() ==> thread_exit_middle_step(trace.spec_index(j), cpu_id)
}

/// A step that starts while the running thread reclaims its process's tables or returns its quota.
pub open spec fn thread_exit_reclaim_phase_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let progress = step.old_u.thread_map.spec_index(step.old_u.cpu_array[cpu_id as int].current_thread->Some_0).syscall_progress;
    &&& progress is Some
    &&& progress->Some_0 is ThreadExitReclaim || progress->Some_0 is ThreadExitQuota
}

/// The number of steps after the first in `trace` that start while the running thread reclaims or returns quota.
#[verifier::opaque]
pub open spec fn thread_exit_reclaim_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 } else { thread_exit_reclaim_count(trace.drop_last(), cpu_id) + if thread_exit_reclaim_phase_step(trace.last(), cpu_id) { 1nat } else { 0nat } }
}

/// The call depth in `k` of the thread running on cpu `cpu_id`.
pub open spec fn thread_exit_entry_call_depth(k: KernelK, cpu_id: CpuId) -> nat {
    k.thrd_mp.spec_index(k.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().call_depth.view()
}

/// At most this many steps of a call that starts in `k`: the reclaim bound, 40 for entering, the descriptors, locking the
/// tables, and finishing, and 34 per killed caller in the chain the running thread takes over.
pub open spec fn thread_exit_step_bound(k: KernelK, cpu_id: CpuId) -> nat {
    process_tables_step_bound() + 40 + 34 * thread_exit_entry_call_depth(k, cpu_id)
}

/// Complete trace of the call, with at most `bound` steps. A cpu no longer Running or marked, or a refused thread its killer has marked,
/// stutters; any other refused thread becomes a zombie in one step; an exit is the partial trace followed by the finish step, with at
/// most `process_tables_step_bound()` steps that reclaim or return quota.
#[verifier::opaque]
pub open spec fn thread_exit_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, bound: nat) -> bool {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let ret = thread_exit_syscall_result(pre, cpu_id);
    &&& trace.len() <= bound
    &&& if cpu.state is Running && !cpu.killed && ret is CpuIdle {
        // the enter step, any middle steps, and the finish step
        let last = trace.last();
        &&& 2 <= trace.len()
        &&& thread_exit_partial_trace(trace.drop_last(), pre, cpu_id)
        &&& last.new_u == post
        &&& thread_exit_finish_step_pre(last.old_u, cpu_id)
        &&& thread_exit_finish_step(last.old_u, post, cpu_id)
        &&& thread_exit_reclaim_count(trace.drop_last(), cpu_id) <= process_tables_step_bound()
    } else if ret is ErrorContainerKilled || ret is ErrorProcessKilled {
        // the refused thread becomes a zombie
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& thread_exit_zombie_step_pre(pre, cpu_id)
        &&& thread_exit_zombie_step(pre, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}
} // verus!
