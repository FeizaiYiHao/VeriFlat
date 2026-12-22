use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

verus! {
/// The result of `syscall_new_container` from the state at entry, in the implementation's check order: malformed
/// arguments or funding, a cpu no longer Running or marked by a killer, a killed parent container, a parent write-held
/// by a live owner below the running process's depth, a zombie parent container, a parent at the maximum tree depth, a
/// killed process or caller, an empty `edp_idx` descriptor, too little caller 4K or 2M quota, a source range
/// below the first user L4 index or with a page that has no present 4K RAM leaf, and a transfer cpu that the parent
/// container does not own or that is not Off. `Success` stands for `SuccessThreeUsize`, whose fresh container, process,
/// and thread pointers the state does not determine.
pub open spec fn new_container_syscall_result(
    pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let parent_container = pre.ctn_mp.spec_index(thread.owning_ctn);
    let process = pre.prc_mp.spec_index(thread.owning_prc);
    let mapping = process.pt->Some_0.mapping_4k;
    let transfer = pre.cpu_arr.spec_index(transfer_cpu_id as int);
    let va_range = spec_va_range_4k(va, len);
    // The child costs nine 4K pages (its three allocators, scheduler, cpu set, root process, page-table object, L4 page, and
    // first thread) and two 2M pages (the container and its PCID allocator); each shared page may add three directory pages.
    if len == 0 || len > usize::MAX / 4096 || len > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
        || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) || process_quota > funding || funding > usize::MAX - 9 - 3 * len {
        RetValueType::Error
    } else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if parent_container.being_killed { RetValueType::ErrorContainerKilled }
    else if parent_container.write_owner is Some && parent_container.write_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if parent_container.zombie { RetValueType::ErrorContainerZombie }
    else if parent_container.depth >= MAX_CONTAINER_TREE_DEPTH { RetValueType::Error }
    else if process.being_killed { RetValueType::ErrorProcessKilled }
    else if thread.being_killed { RetValueType::ErrorThreadKilled }
    else if edp_idx is Some && thread.edp_descriptors.spec_index(edp_idx->Some_0 as int) is None { RetValueType::Error }
    else if thread.quota_4k < 9 + funding + 3 * len || thread.quota_2m < 2 { RetValueType::ErrorNoQuota }
    else if !(user_va_range(pre, va_range) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mapping.dom().contains(va_range.view().spec_index(j)) && !mapping.spec_index(va_range.view().spec_index(j)).is_io) {
        RetValueType::Error
    }
    else if transfer.owning_ctn != thread.owning_ctn { RetValueType::ErrorIpcCpuOwnerMismatch }
    else if !(transfer.state is Off) { RetValueType::ErrorIpcCpuNotOff }
    else { RetValueType::Success }
}

/// The cpu runs a live thread of a live process inside its live, non-zombie container, which is below the
/// maximum container depth; the thread has no syscall in progress; `range` is a nonempty well-formed user
/// range whose every page the process maps as a 4K RAM leaf; `process_quota <= funding`, and the thread's quotas pay
/// for the child's pages, `funding`, and three directory pages per shared page; `transfer_cpu_id` is an
/// Off cpu of the container; a present `edp_idx` names a live descriptor. The cpu, the container
/// and its cpu set, the process, the thread, and that endpoint are unlocked, and the page table is not
/// write-locked and its existing windows over `range` are unlocked.
#[verifier::opaque]
pub open spec fn new_container_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let container = old_u.ctn_mp.spec_index(thread.owning_ctn);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let pagetable = process.pt->Some_0;
    let transfer = old_u.cpu_arr.spec_index(transfer_cpu_id as int);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx->Some_0 as int)->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& container.lock_state is Unlocked
    &&& container.cpu_set_lock is Unlocked
    &&& !container.being_killed
    &&& !container.zombie
    &&& container.depth < MAX_CONTAINER_TREE_DEPTH
    &&& process.lock_state is Unlocked
    &&& !process.being_killed
    &&& process.pt is Some
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pt_window_locks, range)
    &&& range.wf()
    // Nine 4K pages and two 2M pages for the child, as in `new_container_syscall_result`, and up to three directory pages per page.
    &&& 0 < range.len <= (usize::MAX - 9) / 3
    &&& user_va_range(old_u, range)
    &&& process_quota <= funding <= usize::MAX - 9 - 3 * range.len
    &&& thread.quota_4k >= 9 + funding + 3 * range.len
    &&& thread.quota_2m >= 2
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> pagetable.mapping_4k.dom().contains(range.view().spec_index(i)) && !pagetable.mapping_4k.spec_index(range.view().spec_index(i)).is_io
    &&& index_valid(NUM_CPUS, transfer_cpu_id)
    &&& transfer.state is Off
    &&& transfer.owning_ctn == thread.owning_ctn
    &&& edp_idx is Some ==> {
        &&& edp_idx_valid(edp_idx->Some_0)
        &&& thread.edp_descriptors.spec_index(edp_idx->Some_0 as int) is Some
        &&& old_u.edp_mp.dom().contains(edp_ptr)
        &&& old_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
    }
}

/// Entering write-locks the cpu, the container (with the process's depth as its write owner) and its cpu set, the
/// process, the thread, and the endpoint at `edp_idx`, read-locks the process's page table, write-locks its
/// existing windows over `range`, and records the call's arguments in the thread's progress.
#[verifier::opaque]
pub open spec fn new_container_enter_step(
    old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>,
) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let pagetable = process.pt->Some_0;
    let progress = SyscallProgress::NewContainer(NewContainerProgress { range, funding, prc_quota: process_quota, transfer_cpu_id, regs, uses_fp, edp_idx, child_ctn: None });
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(thread.owning_ctn, ContainerU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: Some(LockOwnerId::Some(process.depth)), cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.ctn_mp.spec_index(thread.owning_ctn)
        }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, pt: Some(PageTableU {
                lock_state: pagetable.lock_state.with_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_locking_range(pagetable.pt_window_locks, range, cpu_id),
                ..pagetable
            }), ..process
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        edp_mp: match edp_idx {
            Some(edp_idx) => old_u.edp_mp.insert(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0) }),
            None => old_u.edp_mp,
        },
        ..old_u
    })
}

/// Publication runs while the running thread records a container creation and holds the cpu, its
/// container and that container's cpu set, its process, a read lock on that process's page table, and
/// itself; the recorded transfer cpu is an unlocked Off cpu of the container.
#[verifier::opaque]
pub open spec fn new_container_publish_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let transfer_cpu_id = thread.syscall_progress->Some_0->NewContainer_0.transfer_cpu_id;
    let transfer = old_u.cpu_arr.spec_index(transfer_cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is NewContainer
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& old_u.ctn_mp.spec_index(thread.owning_ctn).lock_state is WriteLocked
    &&& old_u.ctn_mp.spec_index(thread.owning_ctn).cpu_set_lock is WriteLocked
    &&& old_u.prc_mp.dom().contains(thread.owning_prc)
    &&& process.lock_state is WriteLocked
    &&& process.pt is Some
    &&& process.pt->Some_0.lock_state is ReadLocked
    &&& index_valid(NUM_CPUS, transfer_cpu_id)
    &&& transfer.lock_state is Unlocked
    &&& transfer.state is Off
    &&& transfer.owning_ctn == thread.owning_ctn
}

/// Publication creates the child container as the container's last child together with its root
/// process, moves the transfer cpu into it, pays the recorded funding, and starts sharing the recorded
/// range into the root process.
#[verifier::opaque]
pub open spec fn new_container_publish_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let child_ctn_ptr = new_u.ctn_mp.spec_index(thread.owning_ctn).children.last();
    let range = progress->NewContainer_0.range;
    let origin = Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ctn_ptr), ..progress->NewContainer_0 });
    let new_progress = SyscallProgress::Share4k { source_range: range, target_range: range, shared: 0, directory: Map4kDirectory::None, origin };
    kernel_u_container_root_created(old_u, new_u, thread.owning_ctn, child_ctn_ptr, new_u.ctn_mp.spec_index(child_ctn_ptr).root_prc, thrd_ptr,
        progress->NewContainer_0.transfer_cpu_id, progress->NewContainer_0.funding, progress->NewContainer_0.prc_quota, Some(new_progress), cpu_id)
}

/// Finishing runs after the whole recorded range has been shared into the root process of the recorded
/// child of the thread's container, while the running thread holds the cpu, its container and the child
/// container, its process with a read lock on its page table, the root process with its page table,
/// itself, and the endpoint at the recorded valid descriptor index.
#[verifier::opaque]
pub open spec fn new_container_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let child_ctn_ptr = progress->Share4k_origin->NewContainer_0.child_ctn->Some_0;
    let child_container = old_u.ctn_mp.spec_index(child_ctn_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let root_process = old_u.prc_mp.spec_index(child_container.root_prc);
    let edp_idx = progress->Share4k_origin->NewContainer_0.edp_idx;
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx->Some_0 as int)->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& progress is Share4k
    &&& progress->Share4k_origin is NewContainer
    &&& progress->Share4k_shared == progress->Share4k_source_range.len
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& old_u.ctn_mp.spec_index(thread.owning_ctn).lock_state is WriteLocked
    &&& old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& child_container.lock_state is WriteLocked
    &&& child_container.parent == Some(thread.owning_ctn)
    &&& old_u.prc_mp.dom().contains(thread.owning_prc)
    &&& process.lock_state is WriteLocked
    &&& process.pt is Some
    &&& process.pt->Some_0.lock_state.read_held_by(cpu_id)
    &&& old_u.prc_mp.dom().contains(child_container.root_prc)
    &&& root_process.lock_state is WriteLocked
    &&& root_process.pt is Some
    &&& root_process.pt->Some_0.lock_state is WriteLocked
    &&& root_process.owning_ctn == child_ctn_ptr
    &&& edp_idx is Some ==> {
        &&& edp_idx_valid(edp_idx->Some_0)
        &&& old_u.edp_mp.dom().contains(edp_ptr)
        &&& old_u.edp_mp.spec_index(edp_ptr).lock_state is WriteLocked
    }
}

/// The last step creates the root process's first thread with the recorded registers and endpoint,
/// clears the caller's progress, and releases every retained observable lock, including the windows over the recorded
/// range of the parent's and the root process's page tables, and the caller's read hold on the parent's page table.
#[verifier::opaque]
pub open spec fn new_container_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    let ctn_ptr = thread.owning_ctn;
    let child_ctn_ptr = origin->NewContainer_0.child_ctn->Some_0;
    let prc_ptr = thread.owning_prc;
    let root_prc_ptr = old_u.ctn_mp.spec_index(child_ctn_ptr).root_prc;
    let edp_ptr = match origin->NewContainer_0.edp_idx { Some(edp_idx) => thread.edp_descriptors.spec_index(edp_idx as int), None => None };
    let range = origin->NewContainer_0.range;
    let parent_pagetable = old_u.prc_mp.spec_index(prc_ptr).pt->Some_0;
    let root_table = old_u.prc_mp.spec_index(root_prc_ptr).pt->Some_0;
    kernel_u_new_thread_changed(KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp.spec_index(ctn_ptr) })
            .insert(child_ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp.spec_index(child_ctn_ptr) }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked,
            pt: Some(PageTableU {
                lock_state: parent_pagetable.lock_state.without_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_unlocking_range(parent_pagetable.pt_window_locks, range),
                ..parent_pagetable
            }), ..old_u.prc_mp.spec_index(prc_ptr)
        }).insert(root_prc_ptr, ProcessU { lock_state: LockStateU::Unlocked,
            pt: Some(PageTableU {
                lock_state: LockStateU::Unlocked, pt_window_locks: pagetable_window_locks_after_unlocking_range(root_table.pt_window_locks, range), ..root_table
            }), ..old_u.prc_mp.spec_index(root_prc_ptr)
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..thread }),
        edp_mp: match edp_ptr { Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..old_u.edp_mp.spec_index(e) }), None => old_u.edp_mp },
        ..old_u
    }, new_u, root_prc_ptr, thrd_ptr, child_ctn_ptr, cpu_id, new_u.prc_mp.spec_index(root_prc_ptr).owned_thrds.last(), origin->NewContainer_0.regs, origin->NewContainer_0.uses_fp, edp_ptr, None)
}

/// The partial trace after entering: one enter step from `pre`.
#[verifier::opaque]
pub open spec fn new_container_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& trace.len() == 1
    &&& trace.spec_index(0).old_u == pre
    &&& new_container_enter_step_pre(pre, cpu_id, range, funding, process_quota, transfer_cpu_id, edp_idx)
    &&& new_container_enter_step(pre, trace.spec_index(0).new_u, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
}

/// The partial trace after publishing: the partial trace after entering, then the publish step.
#[verifier::opaque]
pub open spec fn new_container_trace_after_publish(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& trace.len() == 2
    &&& new_container_trace_after_enter(trace.take(1), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& new_container_publish_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& new_container_publish_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// The steps from `start` after sharing: the partial trace after publishing at `start`, then only share steps.
#[verifier::opaque]
pub open spec fn new_container_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& 0 <= start
    // Enter, publish, and one to four share steps per page: the leaf and up to three new directories.
    &&& start + range.len + 2 <= trace.len() <= start + 4 * range.len + 2
    &&& new_container_trace_after_publish(trace.subrange(start, start + 2), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& forall|j: int| #![trigger trace.spec_index(j)] start + 2 <= j < trace.len() ==> share_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The steps of a successful call: the partial trace after sharing, then the exit step.
#[verifier::opaque]
pub open spec fn new_container_commit_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    // Enter, publish, one to four share steps per page, and finish.
    let last = trace.last();
    &&& range.len + 3 <= trace.len() <= 4 * range.len + 3
    &&& new_container_trace_after_share(trace.drop_last(), 0, pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& new_container_exit_step_pre(last.old_u, cpu_id)
    &&& new_container_exit_step(last.old_u, last.new_u, cpu_id)
}

/// Complete trace of the call: the commit steps on success, a stutter otherwise.
#[verifier::opaque]
pub open spec fn new_container_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, len: usize, funding: usize,
    process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    if ret is SuccessThreeUsize {
        &&& new_container_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, len), funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
        &&& trace.last().new_u == post
    } else { trace.len() == 0 && post == pre }
}

/// The result and the complete trace of `syscall_new_container`: it succeeds exactly when `new_container_syscall_result` is
/// `Success`, and otherwise returns that result.
pub open spec fn new_container_syscall_spec(
    pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, len: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    &&& new_container_syscall_trace(trace, pre, post, cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, edp_idx, ret)
    &&& (ret is SuccessThreeUsize) == (new_container_syscall_result(pre, cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) is Success)
    &&& !(ret is SuccessThreeUsize) ==> ret == new_container_syscall_result(pre, cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
}
}
