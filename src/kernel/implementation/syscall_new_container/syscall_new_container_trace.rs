use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
use super::syscall_new_container_spec::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
verus! {
/// With the cpu and the container held since the container lock step, acquiring the caller's other context locks (which
/// leaves the cpu and the container as they are) and the source windows over `range`, which turn `old_windows` into `windows`,
/// and recording the progress is the enter step on `pre`/`post`.
pub(super) proof fn new_container_enter_step_from_u(
    pre: KernelU, locked: KernelU, post: KernelU, locked_k: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, edp_ptr: Option<RwLockEndpointPtr>, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool,
    edp_idx: Option<EndpointIdx>, old_windows: Map<WindowVa, LockStateU>, windows: Map<WindowVa, LockStateU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        locked == kernel_k_to_kernel_u(*locked_k),
        locked_k.prc_mp.dom().contains(prc_ptr),
        locked_k.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(locked_k.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let container = pre.ctn_mp.spec_index(ctn_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let transfer = pre.cpu_arr[transfer_cpu_id as int];
            &&& cpu_and_container_held(pre, cpu_id)
            &&& cpu.op is InStep
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& thread.owning_ctn == ctn_ptr
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& container.cpu_set_lock is Unlocked
            &&& !container.being_killed
            &&& !container.zombie
            &&& container.depth < MAX_CONTAINER_TREE_DEPTH
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& process.pt is Some
            &&& !(process.pt->Some_0.lock_state is WriteLocked)
            &&& range.wf()
            &&& 0 < range.len <= (usize::MAX - 9) / 3
            &&& user_va_range(pre, range)
            &&& process_quota <= funding <= usize::MAX - 9 - 3 * range.len
            &&& thread.quota_4k >= 9 + funding + 3 * range.len
            &&& thread.quota_2m >= 2
            &&& forall|i: int| #![trigger range.view()[i]] 0 <= i < range.len
                ==> process.pt->Some_0.mapping_4k.dom().contains(range.view()[i]) && !process.pt->Some_0.mapping_4k[range.view()[i]].is_io
            &&& index_valid(NUM_CPUS, transfer_cpu_id)
            &&& transfer.state is Off
            &&& transfer.owning_ctn == ctn_ptr
            &&& (edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0) && edp_ptr is Some && thread.edp_descriptors[edp_idx->Some_0 as int] == edp_ptr)
            &&& (edp_idx is None ==> edp_ptr is None)
            &&& (edp_ptr is Some ==> pre.edp_mp.dom().contains(edp_ptr->Some_0) && pre.edp_mp.spec_index(edp_ptr->Some_0).lock_state is Unlocked)
        },
        pre.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == old_windows,
        windows == pagetable_window_locks_after_locking_range(old_windows, range, cpu_id),
        pagetable_range_windows_unlocked(old_windows, range),
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: locked_k.ctn_mp.spec_index(ctn_ptr).write_owner_u(), cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id },
                ..pre.ctn_mp[ctn_ptr]
            }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id },
                pt: Some(PageTableU { lock_state: pre.prc_mp[prc_ptr].pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pre.prc_mp[prc_ptr].pt->Some_0 }),
                ..pre.prc_mp[prc_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            edp_mp: match edp_ptr { Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.edp_mp.spec_index(e) }), None => pre.edp_mp },
            ..pre
        }),
        post == (KernelU {
            thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::NewContainer(NewContainerProgress { range, funding, prc_quota: process_quota, transfer_cpu_id, regs, uses_fp, edp_idx, child_ctn: None })),
                ..locked.thrd_mp[thrd_ptr]
            }),
            ..locked
        }),
    ensures
        new_container_enter_step_pre(pre, cpu_id, range, funding, process_quota, transfer_cpu_id, edp_idx),
        new_container_enter_step(pre, post, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
{
    kernel_process_projection_at(locked_k, prc_ptr); reveal(new_container_enter_step_pre); reveal(new_container_enter_step);
    assert_seqs_equal!(locked.cpu_arr, pre.cpu_arr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id },
        syscall_progress: Some(SyscallProgress::NewContainer(NewContainerProgress { range, funding, prc_quota: process_quota, transfer_cpu_id, regs, uses_fp, edp_idx, child_ctn: None })),
        ..pre.thrd_mp.spec_index(thrd_ptr)
    }));
}

/// The caller's write-held context, its recorded progress, and an Off transfer cpu of its container at `krnl` give the publish
/// step's precondition on its user view once the transfer cpu is unlocked, together with the objects that step binds.
pub(super) proof fn new_container_publish_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    record: NewContainerProgress,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, record.transfer_cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewContainer(record)),
        krnl.cpu_arr.spec_index(record.transfer_cpu_id).view().view().view().state is Off,
        krnl.cpu_arr.spec_index(record.transfer_cpu_id).view().view().view().owning_ctn == ctn_ptr,
    ensures
        krnl.cpu_arr.spec_index(record.transfer_cpu_id).value.locking_thread() is None ==> new_container_publish_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr).syscall_progress == Some(SyscallProgress::NewContainer(record)),
        kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr).owning_ctn == ctn_ptr,
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, record.transfer_cpu_id); reveal(new_container_publish_step_pre);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr); kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
}

/// Creating the child container with its root process from `pre` to `post` is the publish step.
pub(super) proof fn new_container_publish_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, child_ptr: RwLockContainerPtr, root_ptr: RwLockProcessPtr, record: NewContainerProgress)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).syscall_progress == Some(SyscallProgress::NewContainer(record)),
        pre.thrd_mp.spec_index(thrd_ptr).owning_ctn == ctn_ptr,
        kernel_u_container_root_created(pre, post, ctn_ptr, child_ptr, root_ptr, thrd_ptr, record.transfer_cpu_id, record.funding, record.prc_quota,
            Some(SyscallProgress::Share4k { source_range: record.range, target_range: record.range, shared: 0, directory: Map4kDirectory::None,
                origin: Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ptr), ..record }) }), cpu_id),
        post.ctn_mp[ctn_ptr].children.last() == child_ptr,
        post.ctn_mp[child_ptr].root_prc == root_ptr,
    ensures
        new_container_publish_step(pre, post, cpu_id),
{ reveal(new_container_publish_step); }

/// The caller's write-held context, both containers and processes with their page tables, the optional endpoint, and the fully
/// shared progress at `krnl` give the exit step's precondition on its user view, together with the objects that step binds.
pub(super) proof fn new_container_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    child_ptr: RwLockContainerPtr, root_ptr: RwLockProcessPtr, edp_ptr: Option<RwLockEndpointPtr>,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), child_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), root_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(root_ptr).view().pt_ptr, TypedLockMode::Write),
        edp_ptr matches Some(e) ==> krnl.edp_mp.dom().contains(e) && typed_lock_map_contains_mode(lctx.endpoint_lock_map(), e, TypedLockMode::Write),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.ctn_mp.dom().contains(child_ptr),
        krnl.prc_mp.dom().contains(root_ptr),
        !krnl.prc_mp.spec_index(root_ptr).view().zombie,
        krnl.prc_mp.spec_index(root_ptr).view().it_ptr is None,
        krnl.prc_mp.spec_index(root_ptr).view_rodata().view().owning_ctn == child_ptr,
        krnl.ctn_mp.spec_index(child_ptr).view().root_prc == root_ptr,
        krnl.ctn_mp.spec_index(child_ptr).view_rodata().view().parent == Some(ctn_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { source_range, shared, origin, .. })
            && shared == source_range.len && origin is NewContainer && origin->NewContainer_0.child_ctn == Some(child_ptr)
            && (origin->NewContainer_0.edp_idx matches Some(i) ==> edp_idx_valid(i) && edp_ptr is Some && krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(i) == edp_ptr),
    ensures
        new_container_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).ctn_mp.spec_index(child_ptr).root_prc == root_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp.spec_index(root_ptr).it is None,
{
    process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); reveal(share_4k_objects_k);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, edp_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, root_ptr, thrd_ptr, None);
    share_4k_write_held_implies_share_4k_locked_and_objects_projected(krnl, lctx, cpu_id);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr); kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
    reveal(new_container_exit_step_pre);
}

/// Creating the root process's first thread while releasing every retained lock but the cpu and the two containers, which turns the window maps
/// `old_source_windows` and `old_root_windows` into `source_windows` and `root_windows` and drops `cpu_id`'s read hold on the
/// parent's page table, is the exit step on `pre`/`post`.
pub(super) proof fn new_container_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    child_ptr: RwLockContainerPtr, root_ptr: RwLockProcessPtr, new_thrd_ptr: RwLockThreadPtr, edp_ptr: Option<RwLockEndpointPtr>, regs: Registers, uses_fp: bool,
    old_source_windows: Map<WindowVa, LockStateU>, source_windows: Map<WindowVa, LockStateU>, old_root_windows: Map<WindowVa, LockStateU>,
    root_windows: Map<WindowVa, LockStateU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let progress = thread.syscall_progress->Some_0;
            let record = progress->Share4k_origin->NewContainer_0;
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& thread.syscall_progress is Some
            &&& progress is Share4k
            &&& progress->Share4k_origin is NewContainer
            &&& progress->Share4k_origin->NewContainer_0.child_ctn == Some(child_ptr)
            &&& progress->Share4k_origin->NewContainer_0.regs == regs
            &&& progress->Share4k_origin->NewContainer_0.uses_fp == uses_fp
            &&& thread.owning_prc == prc_ptr
            &&& thread.owning_ctn == ctn_ptr
            &&& pre.ctn_mp.spec_index(child_ptr).root_prc == root_ptr
            &&& pre.prc_mp.spec_index(root_ptr).it is None
            &&& (record.edp_idx is Some ==> thread.edp_descriptors[record.edp_idx->Some_0 as int] == edp_ptr)
            &&& (record.edp_idx is None ==> edp_ptr is None)
        },
        post.prc_mp.spec_index(root_ptr).owned_thrds.last() == new_thrd_ptr,
        post.prc_mp[prc_ptr].pt->Some_0.lock_state == pre.prc_mp[prc_ptr].pt->Some_0.lock_state.without_reader(cpu_id),
        pre.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == old_source_windows,
        pre.prc_mp[root_ptr].pt->Some_0.pt_window_locks == old_root_windows,
        source_windows == pagetable_window_locks_after_unlocking_range(old_source_windows, pre.thrd_mp[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewContainer_0.range),
        root_windows == pagetable_window_locks_after_unlocking_range(old_root_windows, pre.thrd_mp[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewContainer_0.range),
        kernel_u_new_thread_changed(KernelU {
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                lock_state: LockStateU::Unlocked,
                pt: Some(PageTableU {
                    lock_state: post.prc_mp[prc_ptr].pt->Some_0.lock_state, pt_window_locks: source_windows, ..pre.prc_mp[prc_ptr].pt->Some_0
                }), ..pre.prc_mp[prc_ptr]
            }).insert(root_ptr, ProcessU {
                lock_state: LockStateU::Unlocked,
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, pt_window_locks: root_windows, ..pre.prc_mp[root_ptr].pt->Some_0 }),
                it: None, ..pre.prc_mp[root_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            edp_mp: match edp_ptr { Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.edp_mp.spec_index(e) }), None => pre.edp_mp },
            ..pre
        }, post, root_ptr, thrd_ptr, child_ptr, cpu_id, new_thrd_ptr, regs, uses_fp, edp_ptr, None),
    ensures
        new_container_exit_step(pre, post, cpu_id),
{ reveal(new_container_exit_step); }

/// The container lock step from `pre` recorded at `start`, then the enter step from `mid` to `post`, is the partial trace after
/// entering.
pub(super) proof fn new_container_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId,
    range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>)
    requires
        0 <= start && start + 1 == before.len(),
        before[start].old_u == pre,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, before[start].new_u, cpu_id),
        steps.view() == before.push(KernelStep { old_u: mid, new_u: post }),
        new_container_enter_step_pre(mid, cpu_id, range, funding, process_quota, transfer_cpu_id, edp_idx),
        new_container_enter_step(mid, post, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
    ensures
        new_container_trace_after_enter(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
{ reveal(new_container_trace_after_enter); }

/// The publish step pushed after the partial trace that starts at `start` is the partial trace after publishing.
pub(super) proof fn new_container_trace_publish_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId,
    range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>)
    requires
        0 <= start <= before.len(),
        new_container_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
        steps.view() == before.push(steps.view().last()),
        new_container_publish_step_pre(steps.view().last().old_u, cpu_id),
        new_container_publish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        new_container_trace_after_publish(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
{
    reveal(new_container_trace_after_enter); reveal(new_container_trace_after_publish);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).take(2), before.subrange(start, before.len() as int));
}

/// The share steps pushed after the partial trace that starts at `start` give the partial trace after sharing.
pub(super) proof fn new_container_trace_share_steps(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId,
    range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>)
    requires
        0 <= start <= before.len(),
        new_container_trace_after_publish(before.subrange(start, before.len() as int), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
        before.len() + range.len <= steps.view().len() <= before.len() + 4 * range.len,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> share_4k_middle_step(steps.view()[j], cpu_id),
    ensures
        new_container_trace_after_share(steps.view(), start, pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
{
    reveal(new_container_trace_after_publish); reveal(new_container_trace_after_share);
    assert_seqs_equal!(steps.view().subrange(start, start + 3), before.subrange(start, before.len() as int));
}

/// The finish, child release, and container release steps pushed after the shared partial trace that starts at `start` complete
/// the commit trace.
pub(super) proof fn new_container_trace_finish_steps(steps: Seq<KernelStep>, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId,
    range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>)
    requires
        0 <= start <= before.len(),
        new_container_trace_after_share(before, start, pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
        steps.len() == before.len() + 3,
        steps.subrange(0, before.len() as int) == before,
        new_container_exit_step_pre(steps[before.len() as int].old_u, cpu_id),
        new_container_exit_step(steps[before.len() as int].old_u, steps[before.len() as int].new_u, cpu_id),
        new_container_child_release_step_pre(steps[before.len() as int + 1].old_u, cpu_id),
        new_container_child_release_step(steps[before.len() as int + 1].old_u, steps[before.len() as int + 1].new_u, cpu_id),
        container_release_step_pre(steps[before.len() as int + 2].old_u, cpu_id),
        container_release_step(steps[before.len() as int + 2].old_u, steps[before.len() as int + 2].new_u, cpu_id),
    ensures
        new_container_commit_trace(steps.subrange(start, steps.len() as int), pre, cpu_id, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
{
    reveal(new_container_trace_after_share); reveal(new_container_commit_trace);
    let trace = steps.subrange(start, steps.len() as int);
    assert_seqs_equal!(trace.subrange(0, trace.len() - 3), before.subrange(start, before.len() as int));
    assert_seqs_equal!(before.subrange(start, before.len() as int).subrange(0, 3), before.subrange(start, start + 3));
}

/// The arguments and the caller's cpu, thread, container, process, page table, and transfer cpu at `krnl` decide the syscall result
/// of a call whose second section, if any, starts from `krnl` too: used for the rejections that record no step.
pub(super) proof fn new_container_result_from_k(
    krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId,
    edp_idx: Option<EndpointIdx>, ret: RetValueType,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let thread = krnl.thrd_mp.spec_index(c.current_thrd->Some_0);
            let t = thread.view();
            let container = krnl.ctn_mp.spec_index(t.owning_ctn);
            let process = krnl.prc_mp.spec_index(t.owning_prc);
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pt_ptr);
            let transfer = krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view();
            let owner = container.write_owner_u();
            let va_range = spec_va_range_4k(va, range);
            let bad_args = range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
                || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range) || process_quota_4k > funding_page_count
                || funding_page_count > usize::MAX - 9 - 3 * range;
            let live = !bad_args && c.state is Running && !cpu.being_killed();
            let funded = live && !container.being_killed() && !container.view().zombie && container.view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
                && !process.being_killed() && !thread.being_killed() && !(edp_idx is Some && t.edp_descriptors.spec_index(edp_idx->Some_0) is None)
                && t.quota_4k >= 9 + funding_page_count + 3 * range && t.quota_2m >= 2;
            &&& live ==> krnl.thrd_mp.dom().contains(c.current_thrd->Some_0) && krnl.ctn_mp.dom().contains(t.owning_ctn) && krnl.prc_mp.dom().contains(t.owning_prc)
            &&& funded ==> !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pt_ptr)
            &&& ret == if bad_args { RetValueType::Error }
                else if !(c.state is Running) || cpu.being_killed() { RetValueType::CpuIdle }
                else if container.being_killed() { RetValueType::ErrorContainerKilled }
                else if owner is Some && owner->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth) { RetValueType::ErrorContainerLockOrderConflict }
                else if container.view().zombie { RetValueType::ErrorContainerZombie }
                else if container.view_rodata().view().depth >= MAX_CONTAINER_TREE_DEPTH { RetValueType::Error }
                else if process.being_killed() { RetValueType::ErrorProcessKilled }
                else if thread.being_killed() { RetValueType::ErrorThreadKilled }
                else if edp_idx is Some && t.edp_descriptors.spec_index(edp_idx->Some_0) is None { RetValueType::Error }
                else if t.quota_4k < 9 + funding_page_count + 3 * range || t.quota_2m < 2 { RetValueType::ErrorNoQuota }
                else if !(spec_v2l4index(va) >= table.kernel_l4_end() && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range
                    ==> table.mapping_4k().dom().contains(va_range.view()[j]) && table.mapping_4k()[va_range.view()[j]].present && !table.mapping_4k()[va_range.view()[j]].is_io) {
                    RetValueType::Error
                }
                else if transfer.owning_ctn != t.owning_ctn { RetValueType::ErrorIpcCpuOwnerMismatch }
                else if !(transfer.state is Off) { RetValueType::ErrorIpcCpuNotOff }
                else { RetValueType::Success }
        },
    ensures
        new_container_syscall_result(kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) == ret,
{
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    let t = krnl.thrd_mp.spec_index(thrd_ptr).view();
    let process = krnl.prc_mp.spec_index(t.owning_prc).view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if index_valid(NUM_CPUS, transfer_cpu_id) { kernel_cpu_projection_at(krnl, transfer_cpu_id); }
    if krnl.ctn_mp.dom().contains(t.owning_ctn) { kernel_container_projection_at(krnl, t.owning_ctn); }
    if krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(t.owning_prc) {
        kernel_cpu_thread_projection_at(krnl, cpu_id, t.owning_prc, thrd_ptr, None); kernel_process_projection_at(krnl, t.owning_prc);
        if !process.zombie && krnl.pt_mp.dom().contains(process.pt_ptr) { kernel_l4_end_projection_at(krnl, process.pt_ptr); }
    }
}

/// `pre` passed the call's first section: the arguments are well formed, its cpu runs thread `thrd` of process `prc` in
/// container `ctn` and is not marked by a killer, and the container is unlocked and not marked by a killer.
pub(super) open spec fn new_container_first_section_passed(
    pre: KernelK, cpu_id: CpuId, va: VAddr, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId,
    ctn: RwLockContainerPtr, prc: RwLockProcessPtr, thrd: RwLockThreadPtr,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).view();
    let c = cpu.view().view();
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& 0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && spec_va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id)
    &&& va < usize::MAX - range * 4096 && spec_va_4k_range_valid(va, range)
    &&& process_quota_4k <= funding_page_count && funding_page_count <= usize::MAX - 9 - 3 * range
    &&& c.state is Running && !cpu.being_killed()
    &&& c.current_thrd == Some(thrd)
    &&& pre.thrd_mp.dom().contains(thrd) && pre.prc_mp.dom().contains(prc) && pre.ctn_mp.dom().contains(ctn)
    &&& pre.thrd_mp.spec_index(thrd).view().owning_ctn == ctn
    &&& pre.thrd_mp.spec_index(thrd).view().owning_prc == prc
    &&& !pre.ctn_mp.spec_index(ctn).being_killed()
    &&& pre.ctn_mp.spec_index(ctn).locking_thread() is None
}

/// After a first section that `pre` passed, the caller's container, process, thread, page table, and transfer cpu at `mid`, the
/// state its second section starts from, decide the syscall result.
pub(super) proof fn new_container_result_after_lock_from_k(
    pre: &KernelK, mid: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId,
    edp_idx: Option<EndpointIdx>, ctn: RwLockContainerPtr, prc: RwLockProcessPtr, thrd: RwLockThreadPtr, ret: RetValueType,
)
    requires
        mid.inv(),
        new_container_first_section_passed(*pre, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ctn, prc, thrd),
        mid.thrd_mp.dom().contains(thrd) && mid.prc_mp.dom().contains(prc) && mid.ctn_mp.dom().contains(ctn),
        ({
            let thread = mid.thrd_mp.spec_index(thrd);
            let t = thread.view();
            let container = mid.ctn_mp.spec_index(ctn);
            let process = mid.prc_mp.spec_index(prc);
            let table = whole_pagetable(mid.pt_mp, mid.pt_lower.view(), process.view().pt_ptr);
            let transfer = mid.cpu_arr.spec_index(transfer_cpu_id).view().view().view();
            let va_range = spec_va_range_4k(va, range);
            let funded = !container.view().zombie && container.view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
                && !process.being_killed() && !thread.being_killed() && !(edp_idx is Some && t.edp_descriptors.spec_index(edp_idx->Some_0) is None)
                && t.quota_4k >= 9 + funding_page_count + 3 * range && t.quota_2m >= 2;
            &&& funded ==> !process.view().zombie && mid.pt_mp.dom().contains(process.view().pt_ptr)
            &&& ret == if container.view().zombie { RetValueType::ErrorContainerZombie }
                else if container.view_rodata().view().depth >= MAX_CONTAINER_TREE_DEPTH { RetValueType::Error }
                else if process.being_killed() { RetValueType::ErrorProcessKilled }
                else if thread.being_killed() { RetValueType::ErrorThreadKilled }
                else if edp_idx is Some && t.edp_descriptors.spec_index(edp_idx->Some_0) is None { RetValueType::Error }
                else if t.quota_4k < 9 + funding_page_count + 3 * range || t.quota_2m < 2 { RetValueType::ErrorNoQuota }
                else if !(spec_v2l4index(va) >= table.kernel_l4_end() && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range
                    ==> table.mapping_4k().dom().contains(va_range.view()[j]) && table.mapping_4k()[va_range.view()[j]].present && !table.mapping_4k()[va_range.view()[j]].is_io) {
                    RetValueType::Error
                }
                else if transfer.owning_ctn != ctn { RetValueType::ErrorIpcCpuOwnerMismatch }
                else if !(transfer.state is Off) { RetValueType::ErrorIpcCpuNotOff }
                else { RetValueType::Success }
        }),
    ensures
        new_container_syscall_result(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*mid), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) == ret,
{
    let process = mid.prc_mp.spec_index(prc).view();
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd); kernel_container_projection_at(pre, ctn); kernel_process_projection_at(pre, prc);
    kernel_cpu_projection_at(mid, transfer_cpu_id); kernel_container_projection_at(mid, ctn);
    kernel_cpu_thread_projection_at(mid, cpu_id, prc, thrd, None); kernel_process_projection_at(mid, prc);
    if !process.zombie && mid.pt_mp.dom().contains(process.pt_ptr) { kernel_l4_end_projection_at(mid, process.pt_ptr); }
}

/// A call rejected in its arguments or its first section records no step; its second section would start from `pre`.
pub(super) proof fn new_container_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, va: VAddr, range: usize,
    funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is SuccessThreeUsize),
        range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
            || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range) || process_quota > funding || funding > usize::MAX - 9 - 3 * range
            || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict,
    ensures
        new_container_syscall_trace(trace, pre, pre, cpu_id, va, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx, ret),
        second_section_state(trace, pre) == pre,
{ reveal(new_container_syscall_trace); }

/// A call rejected in its second section records the container lock step from `pre` to `locked` and the release step from
/// `mid` to `post`, pushed since `before`; its second section starts from `mid`.
pub(super) proof fn new_container_trace_rejected(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, locked: KernelU, mid: KernelU, post: KernelU,
    cpu_id: CpuId, va: VAddr, range: usize, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool,
    edp_idx: Option<EndpointIdx>, ret: RetValueType)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: locked }).push(KernelStep { old_u: mid, new_u: post }),
        !(ret is SuccessThreeUsize || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict),
        0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && spec_va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id),
        va < usize::MAX - range * 4096 && spec_va_4k_range_valid(va, range),
        process_quota <= funding && funding <= usize::MAX - 9 - 3 * range,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, locked, cpu_id),
        container_release_step_pre(mid, cpu_id),
        container_release_step(mid, post, cpu_id),
    ensures
        new_container_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, va, range, funding, process_quota,
            transfer_cpu_id, regs, uses_fp, edp_idx, ret),
        second_section_state(steps.view().subrange(before.len() as int, steps.view().len() as int), pre) == mid,
{ reveal(new_container_syscall_trace); }

/// A complete commit trace ending in `post` is the successful syscall trace, whose second section starts from the old state of
/// its second step.
pub(super) proof fn new_container_syscall_trace_from_commit(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr,
    range: usize, funding: usize, process_quota: usize, transfer_cpu_id: CpuId, regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx>, ret: RetValueType)
    requires
        trace.len() > 1,
        new_container_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, range),
            funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx),
        trace.last().new_u == post,
        ret is SuccessThreeUsize,
    ensures
        new_container_syscall_trace(trace, pre, post, cpu_id, va, range, funding, process_quota, transfer_cpu_id, regs, uses_fp, edp_idx, ret),
        second_section_state(trace, pre) == trace[1].old_u,
{ reveal(new_container_syscall_trace); }

/// Releasing the cpu's last child container `child_ptr`, write-held by the cpu while the cpu and its container `ctn_ptr` are held
/// for the running process `prc_ptr`, from `pre` to `post` is the child release step.
pub(super) proof fn new_container_child_release_step_from_k(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    child_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc == Some(prc_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        pre.ctn_mp.spec_index(ctn_ptr).view().children.view().len() > 0,
        pre.ctn_mp.spec_index(ctn_ptr).view().children.view().last() == child_ptr,
        pre.ctn_mp.dom().contains(child_ptr),
        pre.ctn_mp.spec_index(child_ptr).view_rodata().view().parent == Some(ctn_ptr),
        pre.ctn_mp.spec_index(child_ptr).wlocked_by_thread(cpu_id),
        *post == (KernelK { ctn_mp: post.ctn_mp, ..*pre }),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, child_ptr),
        post.ctn_mp.spec_index(child_ptr).locking_thread() is None,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        kernel_cpu_thread_not_wlocked(pre, cpu_id),
    ensures
        new_container_child_release_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        new_container_child_release_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_container_write_released_implies_u_step(pre, post, child_ptr);
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(pre, child_ptr); kernel_process_projection_at(pre, prc_ptr);
    kernel_cpu_thread_not_wlocked_implies_u(pre, cpu_id);
    reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step);
    assert(kernel_k_to_kernel_u(*post).ctn_mp[child_ptr].lock_state != kernel_k_to_kernel_u(*pre).ctn_mp[child_ptr].lock_state);
}

/// Publishing the staged container root from `staged` to `published`, where `staged` is `pre` with its transfer cpu write-locked
/// and `post` is `published` with `progress` recorded and the child's PCID allocator released, then moving the transfer cpu and the
/// thread page `pages[7]` into the child from `post` to `created`, is the root creation on the user views of `pre` and `created`.
pub(super) proof fn new_container_root_created_from_k(
    pre: &KernelK, staged: &KernelK, published: &KernelK, post: &KernelK, created: &KernelK, parent: RwLockContainerPtr, thread: RwLockThreadPtr,
    transfer_cpu_id: CpuId, container_page: PagePtr, pcid_allocator_page: PagePtr, pages: Seq<PagePtr>, funding: usize, funding_pages: Seq<PagePtr>,
    allocator_quota_4k: usize, process_quota_4k: usize, progress: Option<SyscallProgress>, cpu_id: CpuId,
)
    requires
        pre.inv(),
        post.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        page_ptr_2m_valid(container_page),
        funding_pages.len() == funding,
        pre.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == parent,
        publish_staged_container_root_eof_transition_framing(*staged, *published, parent, thread, container_page, pcid_allocator_page, pages[0], pages[1], pages[2],
            pages[3], pages[8], pages[4], pages[5], pages[6], pages[7], funding_pages, allocator_quota_4k, process_quota_4k),
        publish_staged_container_root_eof_preconditions(*staged, parent, thread, container_page, pcid_allocator_page, pages[0], pages[1], pages[2],
            pages[3], pages[8], pages[4], pages[5], pages[6], pages[7], funding_pages, allocator_quota_4k, process_quota_4k),
        *staged == (KernelK { pg_arr: staged.pg_arr, cpu_arr: staged.cpu_arr, ..*pre }),
        *post == (KernelK { pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, pcid_allc_mp: post.pcid_allc_mp, ..*published }),
        post.pcid_allc_mp.unchanged_except(&published.pcid_allc_mp, pcid_allocator_page),
        post.pcid_allc_mp.spec_index(pcid_allocator_page).view() == published.pcid_allc_mp.spec_index(pcid_allocator_page).view(),
        post.pcid_allc_mp.spec_index(pcid_allocator_page).locking_thread() is None,
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, staged.cpu_arr),
        staged.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state is Off,
        staged.cpu_arr.spec_index(transfer_cpu_id).value.wlocked_by_thread(cpu_id),
        forall|i: CpuId| #![trigger staged.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != transfer_cpu_id ==>
            staged.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
        post.thrd_mp.unchanged_except(&published.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..published.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
        post.thrd_mp.spec_index(thread).locking_thread() == published.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == published.thrd_mp.spec_index(thread).being_killed(),
        post.ctn_mp.spec_index(container_page).wlocked_by_thread(cpu_id),
        post.prc_mp.spec_index(pages[4]).wlocked_by_thread(cpu_id),
        post.pt_mp.spec_index(pages[5]).wlocked_by_thread(cpu_id),
        post.cpu_set_mp.spec_index(pages[8]).wlocked_by_thread(cpu_id),
        new_container_moved_pages(container_page, pcid_allocator_page, pages[0], pages[1], pages[2], pages[3], pages[8], pages[4], pages[5], pages[6])
            .union(funding_pages.to_set()).len() == 2 * 512 + 8 + funding,
        created.inv(),
        *created == (KernelK { pg_arr: created.pg_arr, ctn_mp: created.ctn_mp, cpu_arr: created.cpu_arr, cpu_set_mp: created.cpu_set_mp, sched_mp: created.sched_mp, ..*post }),
        created.cpu_arr.entries_unchanged_except(&post.cpu_arr, transfer_cpu_id),
        created.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == container_page,
        created.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state == post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state,
        created.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc == post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc,
        created.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd == post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd,
        created.cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
        created.cpu_arr.spec_index(transfer_cpu_id).value.being_killed() == post.cpu_arr.spec_index(transfer_cpu_id).value.being_killed(),
        forall|s: RwLockSchedulerPtr| #![trigger created.sched_mp.spec_index(s)] post.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(created.sched_mp.spec_index(s)) == scheduler_shards_of(post.sched_mp.spec_index(s)),
        parent != container_page,
        created.cpu_set_mp.spec_index(post.ctn_mp.spec_index(parent).view_rodata().view().cpu_set).locking_thread() is None,
        created.cpu_set_mp.spec_index(post.ctn_mp.spec_index(container_page).view_rodata().view().cpu_set).locking_thread() is None,
        forall|p: RwLockCpuSetPtr| #![trigger created.cpu_set_mp.spec_index(p)] post.cpu_set_mp.dom().contains(p) && p != post.ctn_mp.spec_index(parent).view_rodata().view().cpu_set
            && p != post.ctn_mp.spec_index(container_page).view_rodata().view().cpu_set ==> created.cpu_set_mp.spec_index(p).locking_thread() == post.cpu_set_mp.spec_index(p).locking_thread(),
        forall|p: RwLockCpuSetPtr| #![trigger created.cpu_set_mp.spec_index(p)] post.cpu_set_mp.dom().contains(p) ==> created.cpu_set_mp.spec_index(p).being_killed() == post.cpu_set_mp.spec_index(p).being_killed(),
        created.ctn_mp.dom() == post.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger created.ctn_mp.spec_index(c)] post.ctn_mp.dom().contains(c) ==> {
            &&& created.ctn_mp.spec_index(c).view_rodata() == post.ctn_mp.spec_index(c).view_rodata()
            &&& created.ctn_mp.spec_index(c).view_ghost() == post.ctn_mp.spec_index(c).view_ghost()
            &&& created.ctn_mp.spec_index(c).locking_thread() == post.ctn_mp.spec_index(c).locking_thread()
            &&& created.ctn_mp.spec_index(c).write_owner_u() == post.ctn_mp.spec_index(c).write_owner_u()
            &&& created.ctn_mp.spec_index(c).being_killed() == post.ctn_mp.spec_index(c).being_killed()
            &&& created.ctn_mp.spec_index(c).view() == (Container { owned_pgs: created.ctn_mp.spec_index(c).view().owned_pgs, ..post.ctn_mp.spec_index(c).view() })
            &&& created.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == parent { post.ctn_mp.spec_index(c).view().owned_pgs.view().remove(pages[7]) }
                else if c == container_page { post.ctn_mp.spec_index(c).view().owned_pgs.view().insert(pages[7]) } else { post.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
    ensures
        kernel_u_container_root_created(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*created), parent, container_page, pages[4], thread, transfer_cpu_id, funding,
            process_quota_4k, progress, cpu_id),
        kernel_k_to_kernel_u(*created).ctn_mp[parent].children.last() == container_page,
        kernel_k_to_kernel_u(*created).ctn_mp[container_page].root_prc == pages[4],
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions); reveal(container_cpu_offline_flags_wf); reveal(kernel_cpu_nonlock_fields_unchanged);
    assert(cpu_offline_requests_of(post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page))) == Seq::new(NUM_CPUS as nat, |i: int| false)) by {
        reveal(cpu_offline_requests_of);
        assert_seqs_equal!(cpu_offline_requests_of(post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page))) == Seq::new(NUM_CPUS as nat, |i: int| false));
    };
    assert(scheduler_shards_of(post.sched_mp.spec_index(pages[3])) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty())) by {
        reveal(scheduler_shards_of);
        assert_seqs_equal!(scheduler_shards_of(post.sched_mp.spec_index(pages[3])) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()));
    };
    let moved = new_container_moved_pages(container_page, pcid_allocator_page, pages[0], pages[1], pages[2], pages[3], pages[8], pages[4], pages[5], pages[6])
        .union(funding_pages.to_set());
    assert(moved.contains(container_page) && moved.contains(pages[4]) && moved.contains(pages[8])) by {
        reveal(new_container_moved_pages); reveal(new_container_bootstrap_4k_pages); broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        thread_staged_2m_pages_wf_at(pre.thrd_mp, pre.pg_arr, thread, container_page); page_ptr_2m_valid_implies_page_index_2m_valid(container_page);
        page_2m_all_ptrs_contains_head(page_ptr2page_index(container_page));
    };
    kernel_container_root_created_implies_u_step(pre, post, created, parent, container_page, pages[4], thread, transfer_cpu_id, funding, process_quota_4k, moved, pages[7], pcid_allocator_page, progress, cpu_id);
}
} // verus!
