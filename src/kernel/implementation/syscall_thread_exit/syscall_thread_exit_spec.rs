use vstd::prelude::*;
use crate::*;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::unmap_4k_spec::current_process_tlb_flush_step;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::unmap_4k_spec::current_process_tlb_flush_step;

verus! {
/// The exit of the thread running on `cpu_id` is refused because a killer is reclaiming it: its process is its container's root process,
/// of depth 0, and the container is killed, or its process is another one and is killed.
pub open spec fn thread_exit_refused(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let process = u.prc_mp.spec_index(cpu.current_prc->Some_0);
    if process.depth == 0 { u.ctn_mp.spec_index(cpu.owning_ctn).being_killed } else { process.being_killed }
}

/// The result of `syscall_thread_exit` from the state at entry. A cpu no longer Running or marked by a killer, or an exit that is not
/// refused, returns CpuIdle. A refused thread its killer has already marked returns ErrorThreadKilled and stays on its cpu; any other
/// refused thread becomes a zombie and returns ErrorContainerKilled for its container's root process, else ErrorProcessKilled.
pub open spec fn thread_exit_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if !(cpu.state is Running) || cpu.being_killed || !thread_exit_refused(pre, cpu_id) { RetValueType::CpuIdle }
    else if pre.thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed { RetValueType::ErrorThreadKilled }
    else if pre.prc_mp.spec_index(cpu.current_prc->Some_0).depth == 0 { RetValueType::ErrorContainerKilled }
    else { RetValueType::ErrorProcessKilled }
}

/// The cpu runs a live thread of a live process, and the thread has no syscall in progress. A caller the thread serves is live and
/// waits for its reply, or is the dangling thread of a killed caller. The thread's container is live when the process is its root
/// process, of depth 0. Either the process, the thread, and its caller are unlocked, and the cpu is unlocked or, for a root process,
/// write-locked by `cpu_id` in a step with the container since the container lock step; or, when the 4K cache was drained before a
/// dead caller was freed, all of them and, for a root process, the container are write-locked by `cpu_id` with the cpu in a step.
#[verifier::opaque]
pub open spec fn thread_exit_enter_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let root = process.depth == 0;
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let caller_thread = old_u.thrd_mp.spec_index(thread.caller->Some_0);
    let held = LockStateU::WriteLocked { writer: cpu_id };
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& root ==> !old_u.ctn_mp.spec_index(ctn_ptr).being_killed
    &&& !process.being_killed
    &&& thread.owning_ctn == ctn_ptr
    &&& thread.caller is Some ==> {
        &&& old_u.thrd_mp.dom().contains(thread.caller->Some_0)
        &&& !caller_thread.being_killed
        &&& caller_thread.state.is_reply_waiting()
    }
    &&& {
        ||| {
            &&& if root { cpu_and_container_held(old_u, cpu_id) && cpu.op is InStep } else { cpu.lock_state is Unlocked }
            &&& process.lock_state is Unlocked
            &&& thread.lock_state is Unlocked
            &&& thread.caller is Some ==> caller_thread.lock_state is Unlocked
        }
        ||| {
            &&& cpu.lock_state == held
            &&& cpu.op is InStep
            &&& root ==> cpu_and_container_held(old_u, cpu_id)
            &&& process.lock_state == held
            &&& thread.lock_state == held
            &&& thread.caller is Some
            &&& caller_thread.lock_state == held
        }
    }
}

/// When freeing the running thread's dead caller must drain the cpu's 4K cache first, the locks taken since the enter section began
/// become visible as one step of their own: the cpu, with its operation in a step, the process, the running thread, and the dead
/// caller, all write-locked by `cpu_id`; a root process's container stays as the container lock step left it.
#[verifier::opaque]
pub open spec fn thread_exit_dangling_caller_locked_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let dangling_thrd_ptr = old_u.thrd_mp.spec_index(thrd_ptr).caller->Some_0;
    &&& old_u.thrd_mp.spec_index(thrd_ptr).caller is Some
    &&& old_u.thrd_mp.dom().contains(dangling_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(dangling_thrd_ptr).state is DANGLING
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(thrd_ptr) })
            .insert(dangling_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(dangling_thrd_ptr) }),
        ..old_u
    })
}

/// Entering write-locks the cpu, which a root process, of depth 0, holds with its container since the container lock step, the
/// process, and the thread; wakes the caller the thread serves on shard `cpu_id` of the caller's container with
/// `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else ErrorIpcCalleeExited) or frees
/// the dangling thread of a killed caller (`kernel_u_dead_thread_freed`), drops the thread's caller, and records an exit that has
/// released no descriptor.
#[verifier::opaque]
pub open spec fn thread_exit_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let locked = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    };
    let woken = match old_u.thrd_mp.spec_index(thrd_ptr).caller {
        Some(caller_thrd_ptr) => {
            let caller_thread = locked.thrd_mp.spec_index(caller_thrd_ptr);
            if caller_thread.state is DANGLING {
                kernel_u_dead_thread_freed(KernelU { thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..locked.thrd_mp.spec_index(thrd_ptr) }), ..locked }, caller_thrd_ptr, None)
            } else {
                let caller_ctn_ptr = caller_thread.owning_ctn;
                let scheduler = locked.ctn_mp.spec_index(caller_ctn_ptr).run_queues;
                KernelU {
                    ctn_mp: locked.ctn_mp.insert(caller_ctn_ptr, ContainerU {
                        run_queues: scheduler.update(cpu_id as int, scheduler.spec_index(cpu_id as int).push(caller_thrd_ptr)), ..locked.ctn_mp.spec_index(caller_ctn_ptr)
                    }),
                    thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..locked.thrd_mp.spec_index(thrd_ptr) }).insert(caller_thrd_ptr, ThreadU {
                        state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller_thread.state)), ..caller_thread
                    }),
                    ..locked
                }
            }
        },
        None => locked,
    };
    new_u == (KernelU { thrd_mp: woken.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..woken.thrd_mp.spec_index(thrd_ptr) }), ..woken })
}

/// Dropping a descriptor runs while the running thread records an exit and holds the cpu, its process, itself, and, when the process
/// is its container's root process, of depth 0, the container.
#[verifier::opaque]
pub open spec fn thread_exit_drop_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.prc_mp.spec_index(prc_ptr).depth == 0 ==> old_u.ctn_mp.spec_index(ctn_ptr).lock_state is WriteLocked
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is WriteLocked
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is ThreadExit
}

/// The running thread releases its first descriptor at or after its recorded position: the descriptor is cleared, its
/// unlocked endpoint, still held elsewhere, drops the reference, and the thread records the position after it.
#[verifier::opaque]
pub open spec fn thread_exit_drop_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let next = thread.syscall_progress->Some_0->ThreadExit_next;
    let edp_idx = (new_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    &&& next <= edp_idx < MAX_NUM_ENDPOINT_DESCRIPTORS
    &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] next <= j < edp_idx ==> thread.edp_descriptors.spec_index(j) is None
    &&& thread.edp_descriptors.spec_index(edp_idx as int) is Some
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.lock_state is Unlocked
    &&& endpoint.owning_thrds.len() > 1
    &&& new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(edp_idx as int, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (edp_idx + 1) as EndpointIdx }), ..thread
        }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { owning_thrds: endpoint.owning_thrds.remove((thrd_ptr, edp_idx)), ..endpoint }),
        ..old_u
    })
}

/// The running thread releases its first descriptor at or after its recorded position, which holds the last reference of
/// its unlocked endpoint: the descriptor is cleared, the endpoint is released, and the thread records the position after it.
#[verifier::opaque]
pub open spec fn thread_exit_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let next = thread.syscall_progress->Some_0->ThreadExit_next;
    let edp_idx = (new_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    &&& next <= edp_idx < MAX_NUM_ENDPOINT_DESCRIPTORS
    &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] next <= j < edp_idx ==> thread.edp_descriptors.spec_index(j) is None
    &&& kernel_u_endpoint_released(old_u, new_u, thrd_ptr, edp_idx as int)
    &&& new_u.thrd_mp == old_u.thrd_mp.insert(thrd_ptr, ThreadU {
        edp_descriptors: thread.edp_descriptors.update(edp_idx as int, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (edp_idx + 1) as EndpointIdx }), ..thread
    })
}

/// Reclaiming starts once the running thread, its process's last thread, has released every descriptor and has no caller: the cpu is
/// write-locked by itself, the process, the thread, and, for the container's root process, the container are write-locked, and the
/// process's page table is unlocked.
#[verifier::opaque]
pub open spec fn thread_exit_lock_table_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is ThreadExit
    &&& thread.caller is None
    &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.edp_descriptors.spec_index(j) is None
    &&& old_u.prc_mp.dom().contains(thread.owning_prc)
    &&& process.lock_state is WriteLocked
    &&& process.owned_thrds.len() == 1
    &&& process.pt is Some
    &&& process.pt->Some_0.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& process.depth == 0 ==> old_u.ctn_mp.spec_index(thread.owning_ctn).lock_state is WriteLocked
}

/// Locking the process's page table starts reclaiming and the thread records that nothing is flushed yet.
#[verifier::opaque]
pub open spec fn thread_exit_lock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: false }), ..thread }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.pt->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// Reclaiming runs while the cpu, the process with its page table, the running thread, and, for the container's root process, the
/// container are write-locked and the thread records `progress`.
#[verifier::opaque]
pub open spec fn thread_exit_reclaim_step_pre(old_u: KernelU, cpu_id: CpuId, progress: SyscallProgress) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    &&& current_process_pagetable_op_locked(old_u, cpu_id)
    &&& process.lock_state is WriteLocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& process.depth == 0 ==> old_u.ctn_mp.spec_index(thread.owning_ctn).lock_state is WriteLocked
    &&& process.pt->Some_0.lock_state is WriteLocked
    &&& thread.syscall_progress == Some(progress)
}

/// An IOMMU leaf step removes exactly one 4K mapping, the one at the least mapped IOVA, from the process's write-locked IOMMU
/// table and keeps every other entry.
#[verifier::opaque]
pub open spec fn thread_exit_iommu_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    kernel_u_process_iommu_leaf_removed(old_u, new_u, old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).owning_prc)
}

/// The flush runs before it is recorded, once hiding every user L4 entry has left the process's page table without any
/// 4K, 2M or 1G mapping and without any window lock.
#[verifier::opaque]
pub open spec fn thread_exit_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false })
    &&& pagetable_emptied(old_u.prc_mp.spec_index(thread.owning_prc).pt->Some_0)
}

/// Recording the flush changes the thread's progress and releases this cpu's read hold on the cpu set of the thread's
/// container.
#[verifier::opaque]
pub open spec fn thread_exit_record_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let ctn_ptr = old_u.thrd_mp.spec_index(thrd_ptr).owning_ctn;
    let cpu_set_lock = old_u.ctn_mp.spec_index(ctn_ptr).cpu_set_lock;
    &&& cpu_set_lock.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: true }), ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: cpu_set_lock.without_reader(cpu_id), ..old_u.ctn_mp.spec_index(ctn_ptr) }),
        ..old_u
    })
}

/// Unowning runs after the flush is recorded, once the page table has no 4K, 2M or 1G mapping and no window lock, while the
/// process's IOMMU table, if any, is unlocked.
#[verifier::opaque]
pub open spec fn thread_exit_unown_functions_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true })
    &&& process.it is Some ==> process.it->Some_0.lock_state is Unlocked
    &&& pagetable_emptied(process.pt->Some_0)
}

/// The process gives up its PCI functions: a process with an IOMMU table write-locks it, every function of its page
/// table's array is detached, the table drops its DID, and the IOTLB domain of that DID, if any, is emptied; then every
/// function of the array becomes unowned and the array is emptied.
#[verifier::opaque]
pub open spec fn thread_exit_unown_functions_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    kernel_u_process_pci_functions_released(old_u, new_u, old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).owning_prc, cpu_id)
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
pub open spec fn thread_exit_return_quota_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let progress = thread.syscall_progress->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, progress)
    &&& thread_exit_quota_progress_after(progress) is Some
    &&& process.pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& process.it is Some ==> iommu_table_4k_empty(process.it->Some_0)
}

/// The thread returns the next size of quota after its progress, named by its new progress: the whole quota of that size
/// of the thread and of its process moves to their container.
#[verifier::opaque]
pub open spec fn thread_exit_return_quota_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let container = old_u.ctn_mp.spec_index(thread.owning_ctn);
    let new_progress = new_u.thrd_mp.spec_index(thrd_ptr).syscall_progress;
    let size = new_progress->Some_0->ThreadExitQuota_returned;
    &&& thread.syscall_progress is Some
    &&& new_progress is Some
    &&& new_progress == thread_exit_quota_progress_after(thread.syscall_progress->Some_0)
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(thread.owning_ctn, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k + thread.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m + thread.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g + thread.quota_1g) as usize, ..container },
        }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
            PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
            PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, match size {
            PageSize::SZ4k => ThreadU { quota_4k: 0, syscall_progress: new_progress, ..thread },
            PageSize::SZ2m => ThreadU { quota_2m: 0, syscall_progress: new_progress, ..thread },
            PageSize::SZ1g => ThreadU { quota_1g: 0, syscall_progress: new_progress, ..thread },
        }),
        ..old_u
    })
}

/// Reclaiming ends once every quota size is returned, the locked page table keeps no 4K, 2M or 1G mapping, no window
/// lock and no PCI function, and the locked IOMMU table keeps no 4K mapping.
#[verifier::opaque]
pub open spec fn thread_exit_unlock_table_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let pagetable = process.pt->Some_0;
    &&& thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g })
    &&& pagetable_emptied(pagetable)
    &&& pagetable.pci_functions == Map::<PciBdf, nat>::empty()
    &&& process.it is Some ==> iommu_table_4k_empty(process.it->Some_0)
}

/// The step unlocks the emptied page table and IOMMU table and records `ThreadExitTablesEmptied` in the thread's progress.
#[verifier::opaque]
pub open spec fn thread_exit_unlock_table_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitTablesEmptied), ..thread }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.pt->Some_0 }),
            it: match process.it { Some(iommu_table) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..iommu_table }), None => None },
            ..process
        }),
        ..old_u
    })
}

/// A refund grows the 4K, 2M, or 1G quota of the running thread's container or of one of its ancestors and changes nothing else;
/// `thread_exit_middle_step` allows it once the flush is recorded.
#[verifier::opaque]
pub open spec fn thread_exit_refund_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).owning_ctn;
    kernel_u_container_quota_4k_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_2m_increased(old_u, new_u, ctn_ptr) || kernel_u_container_quota_1g_increased(old_u, new_u, ctn_ptr)
}

/// A step between entering and finishing: releasing a descriptor, releasing an endpoint with its last descriptor, or, for a process's
/// last thread, locking the process's page table, hiding the lowest user L4 entry of the page table, flushing one cpu's TLB for the
/// process's PCID, recording the flush, giving up the process's PCI functions, removing one IOMMU 4K leaf, refunding 4K, 2M or 1G
/// quota to the thread's container or one of its ancestors, returning one size of quota, or unlocking the tables.
pub open spec fn thread_exit_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let old_u = step.old_u;
    let new_u = step.new_u;
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let flushed = SyscallProgress::ThreadExitReclaim { flushed: true };
    ||| thread_exit_drop_step_pre(old_u, cpu_id) && thread_exit_drop_step(old_u, new_u, cpu_id)
    ||| thread_exit_drop_step_pre(old_u, cpu_id) && thread_exit_release_step(old_u, new_u, cpu_id)
    ||| thread_exit_lock_table_step_pre(old_u, cpu_id) && thread_exit_lock_table_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }) && process_pagetable_lowest_l4_hidden(old_u, new_u, thread.owning_prc)
    ||| thread_exit_flush_step_pre(old_u, cpu_id) && current_process_tlb_flush_step(old_u, new_u, cpu_id)
    ||| thread_exit_flush_step_pre(old_u, cpu_id) && thread_exit_record_flush_step(old_u, new_u, cpu_id)
    ||| thread_exit_unown_functions_step_pre(old_u, cpu_id) && thread_exit_unown_functions_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, flushed) && thread_exit_iommu_leaf_step(old_u, new_u, cpu_id)
    ||| thread_exit_reclaim_step_pre(old_u, cpu_id, flushed) && thread_exit_refund_step(old_u, new_u, cpu_id)
    ||| thread_exit_return_quota_step_pre(old_u, cpu_id) && thread_exit_return_quota_step(old_u, new_u, cpu_id)
    ||| thread_exit_unlock_table_step_pre(old_u, cpu_id) && thread_exit_unlock_table_step(old_u, new_u, cpu_id)
}

/// Finishing runs while the running thread records an exit with every descriptor released and no caller, and holds the cpu, its
/// process, itself, and, for the container's root process, the container. A thread with siblings finishes right after its descriptors; a
/// process's last thread finishes after reclaiming, when neither it nor its process keeps any quota.
#[verifier::opaque]
pub open spec fn thread_exit_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& process.depth == 0 ==> container.lock_state is WriteLocked
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& process.lock_state is WriteLocked
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.caller is None
    &&& forall|j: int| #![trigger thread.edp_descriptors.spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.edp_descriptors.spec_index(j) is None
    &&& if process.owned_thrds.len() == 1 {
        &&& thread.syscall_progress->Some_0 == SyscallProgress::ThreadExitTablesEmptied
        &&& process.quota_4k == 0
        &&& process.quota_2m == 0
        &&& process.quota_1g == 0
        &&& thread.quota_4k == 0
        &&& thread.quota_2m == 0
        &&& thread.quota_1g == 0
    } else { thread.syscall_progress->Some_0 is ThreadExit }
}

/// The running thread leaves the kernel and its cpu goes idle: its process absorbs its quota and, when left without threads, becomes
/// a zombie, a zombie root process makes its container a zombie, the container owning the thread's page regains one 4K quota, at most
/// the cpu's default-PCID TLB entry is flushed, and the process is released. The cpu is released too, except for the root process of
/// depth 0, whose cpu and container stay write-held by the cpu for the container release step, the cpu still in its kernel step and
/// the container under its recorded owner: its step reaches the state those two releases leave (`cpu_and_container_unlocked`).
#[verifier::opaque]
pub open spec fn thread_exit_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let process = old_u.prc_mp.spec_index(prc_ptr);
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..old_u
    };
    let exited = if process.depth == 0 { cpu_and_container_unlocked(new_u, cpu_id) } else { new_u };
    &&& process.depth == 0 ==> container_release_step_pre(new_u, cpu_id)
    &&& process.depth == 0 ==> new_u.cpu_arr.spec_index(cpu_id as int).op is InStep && new_u.ctn_mp.spec_index(ctn_ptr).write_owner == container.write_owner
    &&& kernel_u_thread_exit_changed(unlocked, exited, cpu_id, thrd_ptr, false) || kernel_u_thread_exit_changed(unlocked, exited, cpu_id, thrd_ptr, true)
}

/// A refused exit: the cpu runs an unmarked thread with no syscall in progress, the cpu and the thread are unlocked, and the exit is
/// refused.
#[verifier::opaque]
pub open spec fn thread_exit_zombify_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& thread_exit_refused(old_u, cpu_id)
}

/// The refused thread becomes a zombie and the cpu goes idle. The zombie is on no cpu, no run queue and no endpoint queue, keeps its
/// descriptors, its caller, its quota, its page, and its places in its process's thread list and its container's thread set, and only a
/// killer reclaims it. The cpu's default-PCID TLB entry is flushed when the cpu's default-PCID needflush cell is set and kept otherwise;
/// U does not project that cell, so both outcomes are allowed. A non-default PCID of the cpu marked for a flush may show nothing.
#[verifier::opaque]
pub open spec fn thread_exit_zombify_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let zombie = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, fp: None, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    };
    &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..zombie })
    &&& kernel_u_cpu_tlbs_noncurrent_dropped(new_u, zombie.cpu_tlb, cpu_id, KERNEL_DEFAULT_PCID) || kernel_u_cpu_tlbs_noncurrent_dropped(new_u,
        zombie.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }), cpu_id, KERNEL_DEFAULT_PCID)
}

/// The partial trace before finishing: one enter step, from `pre` or, after the lock step of a dead caller from `pre`, from the state
/// that step's drain left, followed by middle steps. For a root process `pre` is the state after its container lock step.
#[verifier::opaque]
pub open spec fn thread_exit_partial_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId) -> bool {
    // the enter step, after the dead caller's lock step when freeing it drained the 4K cache first, then any middle steps
    let locked = thread_exit_dangling_caller_locked_step(pre, trace.spec_index(0).new_u, cpu_id);
    let first = if locked { 1int } else { 0int };
    &&& first < trace.len()
    &&& trace.spec_index(0).old_u == pre
    &&& thread_exit_enter_step_pre(pre, cpu_id)
    &&& thread_exit_enter_step_pre(trace.spec_index(first).old_u, cpu_id)
    &&& thread_exit_enter_step(trace.spec_index(first).old_u, trace.spec_index(first).new_u, cpu_id)
    &&& forall|j: int| #![trigger trace.spec_index(j)] first < j < trace.len() ==> thread_exit_middle_step(trace.spec_index(j), cpu_id)
}

/// A step that starts while the running thread reclaims its process's tables or returns its quota.
pub open spec fn thread_exit_reclaim_phase_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let progress = step.old_u.thrd_mp.spec_index(step.old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress;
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

/// At most this many steps of a call: the reclaim bound, and 40 for the container lock step of a container's root process, locking
/// a dead caller, entering, the descriptors, locking the tables, finishing, and the container release step of a root process.
pub open spec fn thread_exit_step_bound() -> nat { process_tables_step_bound() + 40 }

/// The trace of an exit from its enter step on: the partial trace from `pre`, with at most `process_tables_step_bound()` steps that
/// reclaim or return quota, then the exit step, and, for a container's root process (`root`), the container release step after it.
#[verifier::opaque]
pub open spec fn thread_exit_entered_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, root: bool) -> bool {
    let last = trace.last();
    if root {
        // the enter step, any middle steps, the exit step, which keeps the cpu and the container held, and the release step
        let exit = trace.spec_index(trace.len() - 2);
        &&& 3 <= trace.len()
        &&& thread_exit_partial_trace(trace.subrange(0, trace.len() - 2), pre, cpu_id)
        &&& thread_exit_exit_step_pre(exit.old_u, cpu_id)
        &&& thread_exit_exit_step(exit.old_u, exit.new_u, cpu_id)
        &&& last.new_u == post
        &&& container_release_step_pre(last.old_u, cpu_id)
        &&& container_release_step(last.old_u, post, cpu_id)
        &&& thread_exit_reclaim_count(trace.subrange(0, trace.len() - 2), cpu_id) <= process_tables_step_bound()
    } else {
        // the enter step, any middle steps, and the exit step
        &&& 2 <= trace.len()
        &&& thread_exit_partial_trace(trace.drop_last(), pre, cpu_id)
        &&& last.new_u == post
        &&& thread_exit_exit_step_pre(last.old_u, cpu_id)
        &&& thread_exit_exit_step(last.old_u, post, cpu_id)
        &&& thread_exit_reclaim_count(trace.drop_last(), cpu_id) <= process_tables_step_bound()
    }
}

/// Complete trace of the call, with at most `bound` steps. A cpu no longer Running or marked, or a refused thread its killer has
/// marked, stutters; any other refused thread becomes a zombie in one step; an exit is the trace from its enter step, after the
/// container lock step for a container's root process, of depth 0.
#[verifier::opaque]
pub open spec fn thread_exit_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, bound: nat) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let ret = thread_exit_syscall_result(pre, cpu_id);
    &&& trace.len() <= bound
    &&& if cpu.state is Running && !cpu.being_killed && ret is CpuIdle {
        if pre.prc_mp.spec_index(cpu.current_prc->Some_0).depth == 0 {
            // the container lock step, then the trace from entering, from the state the next section starts from
            &&& 2 <= trace.len()
            &&& trace.spec_index(0).old_u == pre
            &&& container_lock_step_pre(pre, cpu_id)
            &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
            &&& thread_exit_entered_trace(trace.subrange(1, trace.len() as int), trace.spec_index(1).old_u, post, cpu_id, true)
        } else { thread_exit_entered_trace(trace, pre, post, cpu_id, false) }
    } else if ret is ErrorContainerKilled || ret is ErrorProcessKilled {
        // the refused thread becomes a zombie
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& thread_exit_zombify_step_pre(pre, cpu_id)
        &&& thread_exit_zombify_step(pre, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result and the complete trace of `syscall_thread_exit`, at most `bound` steps long.
pub open spec fn thread_exit_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, ret: RetValueType, bound: nat) -> bool {
    &&& ret == thread_exit_syscall_result(pre, cpu_id)
    &&& thread_exit_syscall_trace(trace, pre, post, cpu_id, bound)
}
} // verus!
