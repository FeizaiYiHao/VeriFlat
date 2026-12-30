// Module group: `syscall_new_container_spec`, `syscall_new_container_cpu_spec`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(all(not(feature = "split-crates"), verus_keep_ghost))]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

// ---- syscall_new_container_spec.rs ----
verus! {
/// The result of `syscall_new_container`, in the implementation's check order: from the state at entry `pre`, malformed
/// arguments or funding, a cpu no longer Running or marked by a killer, a killed parent container, and a parent write-held
/// by a live owner below the running process's depth; from `mid`, the state the call's second section starts from once its
/// container lock step holds the parent, a zombie parent container, a parent at the maximum tree depth, a killed process or
/// caller, an empty `edp_idx` descriptor, too little caller 4K or 2M quota, a source range below the first user L4 index or
/// with a page that has no present 4K RAM leaf, and a transfer cpu that the parent container does not own or that is not
/// Off. `Success` stands for `SuccessThreeUsize`, whose fresh container, process, and thread pointers the state does not
/// determine.
pub open spec fn new_container_syscall_result(
    pre: KernelU, mid: KernelU, cpu_id: CpuId, va: VAddr, len: usize, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let parent_container = pre.ctn_mp.spec_index(thread.owning_ctn);
    let process = pre.prc_mp.spec_index(thread.owning_prc);
    let mid_thread = mid.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let held_container = mid.ctn_mp.spec_index(thread.owning_ctn);
    let mid_process = mid.prc_mp.spec_index(thread.owning_prc);
    let mapping = mid_process.pt->Some_0.mapping_4k;
    let transfer = mid.cpu_arr.spec_index(transfer_cpu_id as int);
    let va_range = spec_va_range_4k(va, len);
    // The child costs nine 4K pages (its three allocators, scheduler, cpu set, root process, page-table object, L4 page, and
    // first thread) and two 2M pages (the container and its PCID allocator); each shared page may add three directory pages.
    if len == 0 || len > usize::MAX / 4096 || len > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
        || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) || process_quota > funding || funding > usize::MAX - 9 - 3 * len {
        RetValueType::Error
    } else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if parent_container.being_killed { RetValueType::ErrorContainerKilled }
    else if parent_container.write_owner is Some && parent_container.write_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_container.zombie { RetValueType::ErrorContainerZombie }
    else if held_container.depth >= MAX_CONTAINER_TREE_DEPTH { RetValueType::Error }
    else if mid_process.being_killed { RetValueType::ErrorProcessKilled }
    else if mid_thread.being_killed { RetValueType::ErrorThreadKilled }
    else if edp_idx is Some && mid_thread.edp_descriptors.spec_index(edp_idx->Some_0 as int) is None { RetValueType::Error }
    else if mid_thread.quota_4k < 9 + funding + 3 * len || mid_thread.quota_2m < 2 { RetValueType::ErrorNoQuota }
    else if !(user_va_range(mid, va_range) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len
        ==> mapping.dom().contains(va_range.view().spec_index(j)) && !mapping.spec_index(va_range.view().spec_index(j)).is_io) {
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
/// Off cpu of the container; a present `edp_idx` names a live descriptor. The cpu and the container are held by the cpu
/// since the container lock step; the container's cpu set, the process, the thread, and that endpoint are unlocked, and the
/// page table is not write-locked and its existing windows over `range` are unlocked.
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
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu.op is InStep
    &&& thread.lock_state is Unlocked
    &&& thread.owning_ctn == cpu.owning_ctn
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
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

/// Entering write-locks the container's cpu set, the process, the thread, and the endpoint at `edp_idx`, read-locks the
/// process's page table, write-locks its existing windows over `range`, and records the call's arguments in the thread's
/// progress.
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
        ctn_mp: old_u.ctn_mp.insert(thread.owning_ctn, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.ctn_mp.spec_index(thread.owning_ctn) }),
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
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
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
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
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

/// The finish step creates the root process's first thread with the recorded registers and endpoint, clears the caller's
/// progress, and releases every retained observable lock but the cpu and the two containers, including the windows over the
/// recorded range of the parent's and the root process's page tables, and the caller's read hold on the parent's page table.
#[verifier::opaque]
pub open spec fn new_container_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    let child_ctn_ptr = origin->NewContainer_0.child_ctn->Some_0;
    let prc_ptr = thread.owning_prc;
    let root_prc_ptr = old_u.ctn_mp.spec_index(child_ctn_ptr).root_prc;
    let edp_ptr = match origin->NewContainer_0.edp_idx { Some(edp_idx) => thread.edp_descriptors.spec_index(edp_idx as int), None => None };
    let range = origin->NewContainer_0.range;
    let parent_pagetable = old_u.prc_mp.spec_index(prc_ptr).pt->Some_0;
    let root_table = old_u.prc_mp.spec_index(root_prc_ptr).pt->Some_0;
    kernel_u_new_thread_changed(KernelU {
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

/// Releasing the child runs after the finish step while the cpu and its container are held by the cpu, the thread the cpu
/// runs is not, and the container's last child, a child of it, is write-locked by the cpu.
#[verifier::opaque]
pub open spec fn new_container_child_release_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let children = old_u.ctn_mp.spec_index(cpu.owning_ctn).children;
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_thread_not_held(old_u, cpu_id)
    &&& children.len() > 0
    &&& old_u.ctn_mp.dom().contains(children.last())
    &&& old_u.ctn_mp.spec_index(children.last()).parent == Some(cpu.owning_ctn)
    &&& old_u.ctn_mp.spec_index(children.last()).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
}

/// Releasing the child unlocks the container's last child and changes nothing else.
#[verifier::opaque]
pub open spec fn new_container_child_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let child_ctn_ptr = old_u.ctn_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn).children.last();
    new_u == (KernelU { ctn_mp: old_u.ctn_mp.insert(child_ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp.spec_index(child_ctn_ptr) }), ..old_u })
}

/// The partial trace after entering: the container lock step from `pre`, then the enter step.
#[verifier::opaque]
pub open spec fn new_container_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& trace.len() == 2
    &&& trace.spec_index(0).old_u == pre
    &&& container_lock_step_pre(pre, cpu_id)
    &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
    &&& new_container_enter_step_pre(trace.spec_index(1).old_u, cpu_id, range, funding, process_quota, transfer_cpu_id, edp_idx)
    &&& new_container_enter_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
}

/// The partial trace after publishing: the partial trace after entering, then the publish step.
#[verifier::opaque]
pub open spec fn new_container_trace_after_publish(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& trace.len() == 3
    &&& new_container_trace_after_enter(trace.take(2), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& new_container_publish_step_pre(trace.spec_index(2).old_u, cpu_id)
    &&& new_container_publish_step(trace.spec_index(2).old_u, trace.spec_index(2).new_u, cpu_id)
}

/// The steps from `start` after sharing: the partial trace after publishing at `start`, then only share steps.
#[verifier::opaque]
pub open spec fn new_container_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    &&& 0 <= start
    // Lock, enter, publish, and one to four share steps per page: the leaf and up to three new directories.
    &&& start + range.len + 3 <= trace.len()
    &&& new_container_trace_after_publish(trace.subrange(start, start + 3), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& forall|j: int| #![trigger trace.spec_index(j)] start + 3 <= j < trace.len() ==> share_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The steps of a successful call: the partial trace after sharing, then the finish step, the child release step, and the
/// container release step.
#[verifier::opaque]
pub open spec fn new_container_commit_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>) -> bool {
    // Lock, enter, publish, one to four share steps per page, finish, child release, and release.
    let n = trace.len();
    let finish = trace.spec_index(n - 3);
    let child_release = trace.spec_index(n - 2);
    let release = trace.spec_index(n - 1);
    &&& range.len + 6 <= n
    &&& new_container_trace_after_share(trace.subrange(0, n - 3), 0, pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
    &&& new_container_exit_step_pre(finish.old_u, cpu_id)
    &&& new_container_exit_step(finish.old_u, finish.new_u, cpu_id)
    &&& new_container_child_release_step_pre(child_release.old_u, cpu_id)
    &&& new_container_child_release_step(child_release.old_u, child_release.new_u, cpu_id)
    &&& container_release_step_pre(release.old_u, cpu_id)
    &&& container_release_step(release.old_u, release.new_u, cpu_id)
}

/// Complete trace of the call: the commit steps on success; malformed arguments or a rejection at the cpu or the container
/// record no step and leave the state unchanged; any later rejection records the container lock step and the release step.
#[verifier::opaque]
pub open spec fn new_container_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, len: usize, funding: usize,
    process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    if ret is SuccessThreeUsize {
        &&& new_container_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, len), funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx)
        &&& trace.last().new_u == post
    } else if len == 0 || len > usize::MAX / 4096 || len > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
        || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) || process_quota > funding || funding > usize::MAX - 9 - 3 * len
        || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        trace.len() == 0 && post == pre
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& container_release_step_pre(last.old_u, cpu_id)
        &&& container_release_step(last.old_u, post, cpu_id)
    }
}

/// The result and the complete trace of `syscall_new_container`: it succeeds exactly when `new_container_syscall_result` is
/// `Success`, and otherwise returns that result.
pub open spec fn new_container_syscall_spec(
    pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, len: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    &&& new_container_syscall_trace(trace, pre, post, cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, edp_idx, ret)
    &&& (ret is SuccessThreeUsize) == (new_container_syscall_result(pre, second_section_state(trace, pre), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) is Success)
    &&& !(ret is SuccessThreeUsize) ==> ret == new_container_syscall_result(pre, second_section_state(trace, pre), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
}
}

// ---- syscall_new_container_cpu_spec.rs ----
verus! {
/// Moves one Off CPU owned by the parent container into the new child container's
/// CPU set. Every other kernel object is unchanged.
#[verifier::opaque]
pub(super) open spec fn new_container_cpu_transfer_eof_transition_framing(
    pre: KernelK, post: KernelK, parent_container: RwLockContainerPtr, child_container: RwLockContainerPtr,
    parent_cpu_set: RwLockCpuSetPtr, child_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, thread_id: LockThreadId,
) -> bool {
    &&& post == (KernelK { cpu_arr: post.cpu_arr, cpu_set_mp: post.cpu_set_mp, ..pre })
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& forall|cpu_i: CpuId| #![trigger pre.cpu_arr.spec_index(cpu_i)] #![trigger post.cpu_arr.spec_index(cpu_i)] index_valid(NUM_CPUS, cpu_i) && cpu_i != transfer_cpu_id ==> post.cpu_arr.spec_index(cpu_i) == pre.cpu_arr.spec_index(cpu_i)
    &&& {
        let before = pre.cpu_arr.spec_index(transfer_cpu_id).view();
        let after = post.cpu_arr.spec_index(transfer_cpu_id).view();
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.locking_thread() is Write
        &&& after.locking_thread()->Write_thrd_id == thread_id
        &&& after.view().view() == CpuView { owning_ctn: child_container, ctn_depth: pre.ctn_mp.spec_index(child_container).view_rodata().view().depth, ..before.view().view() }
        &&& after.view().wf()
        &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
    }
    &&& post.cpu_set_mp.dom() == pre.cpu_set_mp.dom()
    &&& forall|key: RwLockCpuSetPtr|
        #![trigger pre.cpu_set_mp.spec_index(key)]
        #![trigger post.cpu_set_mp.spec_index(key)]
        pre.cpu_set_mp.dom().contains(key) ==> {
            let before = pre.cpu_set_mp.spec_index(key);
            let after = post.cpu_set_mp.spec_index(key);
            &&& !(key == parent_cpu_set || key == child_cpu_set) ==> after == before
            &&& (key == parent_cpu_set || key == child_cpu_set) ==> {
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.locking_thread() is Write
                &&& after.locking_thread()->Write_thrd_id == thread_id
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& after.view().owned_cpus.view() == if key == parent_cpu_set { before.view().owned_cpus.view().remove(transfer_cpu_id) } else { before.view().owned_cpus.view().insert(transfer_cpu_id) }
                &&& after.view().owned_cpus.off_view() == if key == parent_cpu_set { before.view().owned_cpus.off_view().remove(transfer_cpu_id) } else { before.view().owned_cpus.off_view().insert(transfer_cpu_id) }
                &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, key == child_cpu_set)
                &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, key == child_cpu_set)
                &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int + if key == parent_cpu_set { -1int } else { 1int }
            }
        }
}
}
