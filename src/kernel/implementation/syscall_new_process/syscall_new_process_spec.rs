use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

verus! {
/// The result of `syscall_new_process` and its endpoint and IOMMU variants from the state at entry, in
/// the implementation's check order: malformed arguments, a cpu no longer Running or marked by a killer, a killed process or caller, no free PCID in
/// the caller's container, an empty `edp_idx` descriptor, too little caller 4K quota, and a
/// range below the first user L4 index or with a page that has no present 4K RAM leaf. `Success` stands for
/// the variant's success value, whose fresh process, IOMMU table, and thread pointers the state does
/// not determine.
pub open spec fn new_process_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let mapping = pre.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_4k;
    // The child's own 4K pages: its process, page-table object, L4 page, and first thread, plus the IOMMU table object and
    // its root page with an IOMMU table; every shared page may add three directory pages (L3, L2, L1) to the child's table.
    let base: usize = if with_iommu { 6 } else { 4 };
    let va_range = spec_va_range_4k(va, len);
    if len == 0 || len > usize::MAX / 4096 || len > (usize::MAX - base) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) {
        RetValueType::Error
    } else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if pre.process_map.spec_index(thread.owning_proc).killed { RetValueType::ErrorProcessKilled }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if pre.container_map.spec_index(thread.owning_container).free_pcids.len() == 0 { RetValueType::ErrorNoPcid }
    else if edp_idx is Some && thread.endpoint_descriptors.spec_index(edp_idx->Some_0 as int) is None { RetValueType::Error }
    else if thread.quota_4k < base + 3 * len { RetValueType::ErrorNoQuota }
    else if user_va_range(pre, va_range) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mapping.dom().contains(va_range.view().spec_index(j)) && !mapping.spec_index(va_range.view().spec_index(j)).is_io {
        RetValueType::Success
    } else { RetValueType::Error }
}

/// The cpu runs a live thread of a live process; the thread has no syscall in progress; `range` is
/// a nonempty well-formed user range whose every page the process maps; the thread's container has a
/// free PCID; the thread's 4K quota pays for the new process's pages and three directory pages per
/// shared page; a present `edp_idx` names a live descriptor. The cpu, the process, the thread,
/// and that endpoint are unlocked, the page table is not write-locked and its existing windows over `range` are unlocked, and
/// the container is never locked.
#[verifier::opaque]
pub open spec fn new_process_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let container = old_u.container_map.spec_index(thread.owning_container);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let edp_ptr = thread.endpoint_descriptors.spec_index(edp_idx->Some_0 as int)->Some_0;
    // The child's own pages, as in `new_process_syscall_result`; each shared page may cost three directory pages.
    let base: usize = if with_iommu { 6 } else { 4 };
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& container.free_pcids.len() > 0
    &&& process.lock_state is Unlocked
    &&& !process.killed
    &&& process.pagetable is Some
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, range)
    &&& range.wf()
    &&& 0 < range.len <= (usize::MAX - base) / 3
    &&& user_va_range(old_u, range)
    &&& thread.quota_4k >= base + 3 * range.len
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> pagetable.mapping_4k.dom().contains(range.view().spec_index(i)) && !pagetable.mapping_4k.spec_index(range.view().spec_index(i)).is_io
    &&& edp_idx is Some ==> {
        &&& edp_idx_valid(edp_idx->Some_0)
        &&& thread.endpoint_descriptors.spec_index(edp_idx->Some_0 as int) is Some
        &&& old_u.endpoint_map.dom().contains(edp_ptr)
        &&& old_u.endpoint_map.spec_index(edp_ptr).lock_state is Unlocked
    }
}

/// Entering write-locks the cpu, the process, the thread, and the endpoint at `edp_idx`, read-locks the process's page table
/// and write-locks its existing windows over `range`, takes the last free PCID of the thread's container, and records it with
/// the call's arguments in the thread's progress.
#[verifier::opaque]
pub open spec fn new_process_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let free_pcids = old_u.container_map[thread.owning_container].free_pcids;
    let progress = SyscallProgress::NewProcess(NewProcessProgress { range, regs, endpoint_index: edp_idx, with_iommu, pcid: free_pcids.last(), child: None });
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        container_map: old_u.container_map.insert(thread.owning_container, ContainerU { free_pcids: free_pcids.drop_last(), ..old_u.container_map[thread.owning_container] }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, pagetable: Some(PageTableU {
                lock_state: pagetable.lock_state.with_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_locking_range(pagetable.pagetable_window_locks, range, cpu_id),
                ..pagetable
            }), ..process
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        endpoint_map: match edp_idx {
            Some(edp_idx) => old_u.endpoint_map.insert(thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.endpoint_map.spec_index(thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0) }),
            None => old_u.endpoint_map,
        },
        ..old_u
    })
}

/// Publication runs while the running thread records a process creation and holds the cpu, its
/// process, a read lock on that process's page table, and itself, and the process's depth leaves room for a child.
#[verifier::opaque]
pub open spec fn new_process_publish_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is NewProcess
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& process.lock_state is WriteLocked
    &&& process.depth < usize::MAX
    &&& process.pagetable is Some
    &&& process.pagetable->Some_0.lock_state is ReadLocked
}

/// Publication creates the child as the process's last child with empty write-locked tables and the PCID recorded at entry,
/// consumes the thread's 4K quota for the child's pages, releases the process, and starts sharing the recorded range into the
/// child.
#[verifier::opaque]
pub open spec fn new_process_publish_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let parent_prc_ptr = thread.owning_proc;
    let ctn_ptr = thread.owning_container;
    let progress = thread.syscall_progress->Some_0;
    let child_prc_ptr = new_u.process_map[parent_prc_ptr].children.last();
    let child_pcid = progress->NewProcess_0.pcid;
    let ancestors = old_u.process_map[parent_prc_ptr].uppertree_seq.push(parent_prc_ptr);
    let empty_table = PageTableU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(), mapping_1g: Map::empty(),
        pagetable_window_locks: Map::empty(), pci_functions: Map::empty(),
    };
    // The child's process, page-table object, and L4 page, plus the IOMMU table object and its root page with an IOMMU table.
    let cost: usize = if progress->NewProcess_0.with_iommu { 5 } else { 3 };
    let range = progress->NewProcess_0.range;
    let origin = Share4kOrigin::NewProcess(NewProcessProgress { child: Some(child_prc_ptr), ..progress->NewProcess_0 });
    let new_progress = SyscallProgress::Share4k { source_range: range, target_range: range, shared: 0, directory: Map4kDirectory::None, origin };
    &&& !old_u.process_map.dom().contains(child_prc_ptr)
    &&& thread.quota_4k >= cost
    &&& new_u.process_map.dom() == old_u.process_map.dom().insert(child_prc_ptr)
    &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> new_u.process_map[p] == (ProcessU {
        lock_state: if p == parent_prc_ptr { LockStateU::Unlocked } else { old_u.process_map[p].lock_state },
        children: if p == parent_prc_ptr { old_u.process_map[p].children.push(child_prc_ptr) } else { old_u.process_map[p].children },
        subtree_set: if ancestors.contains(p) { old_u.process_map[p].subtree_set.insert(child_prc_ptr) } else { old_u.process_map[p].subtree_set },
        ..old_u.process_map[p]
    })
    &&& new_u.process_map.spec_index(child_prc_ptr) == (ProcessU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false, pagetable: Some(empty_table),
        iommu_table: if progress->NewProcess_0.with_iommu { Some(empty_table) } else { None }, pcid: child_pcid, owning_container: ctn_ptr,
        quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent_prc_ptr), children: Seq::empty(),
        depth: (old_u.process_map.spec_index(parent_prc_ptr).depth + 1) as usize, uppertree_seq: ancestors, subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
    })
    &&& new_u == (KernelU {
        process_map: new_u.process_map,
        container_map: old_u.container_map.insert(ctn_ptr, ContainerU { owned_processes: old_u.container_map[ctn_ptr].owned_processes.insert(child_prc_ptr), ..old_u.container_map[ctn_ptr] }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - cost) as usize, syscall_progress: Some(new_progress), ..thread }),
        ..old_u
    })
}

/// Finishing runs after the whole recorded range has been shared into the recorded child of the
/// thread's container, while the running thread holds the cpu, a read lock on its process's page table,
/// the child and its tables, itself, and the endpoint at the recorded valid descriptor index.
#[verifier::opaque]
pub open spec fn new_process_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let origin = progress->Share4k_origin;
    let parent_process = old_u.process_map.spec_index(thread.owning_proc);
    let child_process = old_u.process_map.spec_index(origin->NewProcess_0.child->Some_0);
    let edp_ptr = thread.endpoint_descriptors.spec_index(origin->NewProcess_0.endpoint_index->Some_0 as int)->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& progress is Share4k
    &&& origin is NewProcess
    &&& progress->Share4k_shared == progress->Share4k_source_range.len
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& parent_process.pagetable is Some
    &&& parent_process.pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& old_u.process_map.dom().contains(origin->NewProcess_0.child->Some_0)
    &&& child_process.lock_state is WriteLocked
    &&& child_process.pagetable is Some
    &&& child_process.pagetable->Some_0.lock_state is WriteLocked
    &&& child_process.iommu_table is Some ==> child_process.iommu_table->Some_0.lock_state is WriteLocked
    &&& child_process.owning_container == thread.owning_container
    &&& origin->NewProcess_0.endpoint_index is Some ==> {
        &&& edp_idx_valid(origin->NewProcess_0.endpoint_index->Some_0)
        &&& old_u.endpoint_map.dom().contains(edp_ptr)
        &&& old_u.endpoint_map.spec_index(edp_ptr).lock_state is WriteLocked
    }
}

/// The last step creates the child's first thread with the recorded registers and endpoint,
/// clears the caller's progress, and releases every retained observable lock, including the windows over the recorded range
/// of both page tables, and drops the cpu's read hold on the parent's page table (other readers may remain).
#[verifier::opaque]
pub open spec fn new_process_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    let parent_prc_ptr = thread.owning_proc;
    let child_prc_ptr = origin->NewProcess_0.child->Some_0;
    let child_process = old_u.process_map.spec_index(child_prc_ptr);
    let edp_ptr = match origin->NewProcess_0.endpoint_index { Some(edp_idx) => thread.endpoint_descriptors.spec_index(edp_idx as int), None => None };
    let range = origin->NewProcess_0.range;
    let parent_pagetable = old_u.process_map.spec_index(parent_prc_ptr).pagetable->Some_0;
    let child_pagetable = child_process.pagetable->Some_0;
    kernel_u_new_thread_changed(KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        process_map: old_u.process_map.insert(parent_prc_ptr, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: parent_pagetable.lock_state.without_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_unlocking_range(parent_pagetable.pagetable_window_locks, range), ..parent_pagetable
            }), ..old_u.process_map.spec_index(parent_prc_ptr)
        }).insert(child_prc_ptr, ProcessU {
            lock_state: LockStateU::Unlocked, pagetable: Some(PageTableU {
                lock_state: LockStateU::Unlocked, pagetable_window_locks: pagetable_window_locks_after_unlocking_range(child_pagetable.pagetable_window_locks, range), ..child_pagetable
            }),
            iommu_table: match child_process.iommu_table { Some(iommu_table) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..iommu_table }), None => None }, ..child_process
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..thread }),
        endpoint_map: match edp_ptr {
            Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..old_u.endpoint_map.spec_index(e) }),
            None => old_u.endpoint_map,
        },
        ..old_u
    }, new_u, child_prc_ptr, thrd_ptr, thread.owning_container, cpu_id, new_u.process_map.spec_index(child_prc_ptr).owned_threads.last(), origin->NewProcess_0.regs, edp_ptr, None)
}

/// The partial trace after entering: one enter step from `pre`.
#[verifier::opaque]
pub open spec fn new_process_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& trace.len() == 1
    &&& trace.spec_index(0).old_u == pre
    &&& new_process_enter_step_pre(pre, cpu_id, range, edp_idx, with_iommu)
    &&& new_process_enter_step(pre, trace.spec_index(0).new_u, cpu_id, range, regs, edp_idx, with_iommu)
}

/// The partial trace after publishing: the partial trace after entering, then the publish step.
#[verifier::opaque]
pub open spec fn new_process_trace_after_publish(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& trace.len() == 2
    &&& new_process_trace_after_enter(trace.take(1), pre, cpu_id, range, regs, edp_idx, with_iommu)
    &&& new_process_publish_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& new_process_publish_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// The steps from `start` after sharing: the partial trace after publishing at `start`, then only share steps.
#[verifier::opaque]
pub open spec fn new_process_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& 0 <= start
    // Enter, publish, and one to four share steps per page: the leaf and up to three new directories.
    &&& start + range.len + 2 <= trace.len()
    &&& new_process_trace_after_publish(trace.subrange(start, start + 2), pre, cpu_id, range, regs, edp_idx, with_iommu)
    &&& forall|j: int| #![trigger trace.spec_index(j)] start + 2 <= j < trace.len() ==> share_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The steps of a successful call: the partial trace after sharing, then the finish step.
#[verifier::opaque]
pub open spec fn new_process_commit_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    // Enter, publish, one to four share steps per page, and finish.
    let last = trace.last();
    &&& range.len as int + 3 <= trace.len() as int
    &&& new_process_trace_after_share(trace.drop_last(), 0, pre, cpu_id, range, regs, edp_idx, with_iommu)
    &&& new_process_exit_step_pre(last.old_u, cpu_id)
    &&& new_process_exit_step(last.old_u, last.new_u, cpu_id)
}

/// Complete trace of the call: the commit steps on success, a stutter otherwise.
#[verifier::opaque]
pub open spec fn new_process_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, len: usize, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType) -> bool {
    if ret is SuccessPairUsize || ret is SuccessThreeUsize {
        &&& new_process_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, len), regs, edp_idx, with_iommu)
        &&& trace.last().new_u == post
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The observable result and transition trace for all new-process variants.
pub open spec fn new_process_syscall_spec(
    pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize,
    regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType,
) -> bool {
    let succeeded = if with_iommu { ret is SuccessThreeUsize } else { ret is SuccessPairUsize };
    let expected = new_process_syscall_result(pre, cpu_id, va, range, edp_idx, with_iommu);
    &&& new_process_syscall_trace(trace, pre, post, cpu_id, va, range, regs, edp_idx, with_iommu, ret)
    &&& succeeded == (expected is Success)
    &&& !succeeded ==> ret == expected
    &&& succeeded ==> range > 0 && spec_va_range_4k(va, range).wf()
}

pub open spec fn new_process_syscall_post(pre: KernelU, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, ret: RetValueType) -> bool {
    &&& new_process_syscall_spec(pre, kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, regs, None, false, ret)
    &&& ret is SuccessPairUsize ==> {
        let child_ptr = ret->SuccessPairUsize_value1;
        let thrd_ptr = ret->SuccessPairUsize_value2;
        &&& post.thrd_mp.dom().contains(thrd_ptr)
        &&& post.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
        &&& post.thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_ptr
    }
}

pub open spec fn new_process_with_endpoint_syscall_post(
    pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, range: usize, regs: Registers, edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    &&& new_process_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, regs, Some(edp_idx), false, ret)
    &&& ret is SuccessPairUsize ==> {
        let current_thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
        let child_ptr = ret->SuccessPairUsize_value1;
        let thrd_ptr = ret->SuccessPairUsize_value2;
        &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.wf()
        &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(edp_idx) is Some
        &&& post.thrd_mp.dom().contains(thrd_ptr)
        &&& post.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
        &&& post.thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_ptr
        &&& post.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.wf()
        &&& post.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) == pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(edp_idx)
    }
}

pub open spec fn new_process_with_iommu_and_endpoint_syscall_post(
    pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, range: usize, regs: Registers, edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    &&& new_process_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, regs, Some(edp_idx), true, ret)
    &&& ret is SuccessThreeUsize ==> {
        let current_thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
        let child_ptr = ret->SuccessThreeUsize_value1;
        let iommu_table_ptr = ret->SuccessThreeUsize_value2;
        let thrd_ptr = ret->SuccessThreeUsize_value3;
        &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.wf()
        &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(edp_idx) is Some
        &&& post.prc_mp.dom().contains(child_ptr)
        &&& post.prc_mp.spec_index(child_ptr).view().iommu_table == Some(iommu_table_ptr)
        &&& post.it_mp.dom().contains(iommu_table_ptr)
        &&& post.it_mp.spec_index(iommu_table_ptr).view().is_empty()
        &&& post.thrd_mp.dom().contains(thrd_ptr)
        &&& post.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
        &&& post.thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_ptr
        &&& post.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.wf()
        &&& post.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) == pre.thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(edp_idx)
    }
}
}
