use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::*;

verus! {
/// A cpu that is not running or is marked by a killer makes the container kill return CpuIdle.
pub(crate) proof fn kill_container_idle_pre_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize)
    requires
        index_valid(NUM_CPUS, cpu_id),
        !(krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !krnl.cpu_arr.spec_index(cpu_id).view().being_killed()),
    ensures kill_container_syscall_result(kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*krnl), cpu_id, child_idx) is CpuIdle,
{ kernel_cpu_projection_at(krnl, cpu_id); }

/// On a running unmarked cpu that runs `thrd_ptr` of `prc_ptr` in `ctn_ptr`, a marked container or a container write-held
/// by a live owner below the process's depth at entry `pre`, and a marked process or thread, a child index past the
/// container's children, and a marked child container in `mid`, the state the second section starts from, each reject
/// the kill.
pub(crate) proof fn kill_container_result_pre_from_k(
    pre: &KernelK, mid: &KernelK, cpu_id: CpuId, child_idx: usize, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        mid.ctn_mp.dom().contains(ctn_ptr),
        mid.prc_mp.dom().contains(prc_ptr),
        mid.thrd_mp.dom().contains(thrd_ptr),
    ensures
        ({
            let container = pre.ctn_mp.spec_index(ctn_ptr);
            let children = mid.ctn_mp.spec_index(ctn_ptr).view().children.view();
            let owner = container.write_owner_u();
            let conflict = owner is Some && owner->Some_0 < LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth);
            let live = !container.being_killed() && !conflict && !mid.prc_mp.spec_index(prc_ptr).being_killed() && !mid.thrd_mp.spec_index(thrd_ptr).being_killed();
            let result = kill_container_syscall_result(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*mid), cpu_id, child_idx);
            &&& kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int].owning_ctn == ctn_ptr
            &&& kernel_k_to_kernel_u(*pre).ctn_mp[ctn_ptr].being_killed == container.being_killed()
            &&& container.being_killed() ==> result is ErrorContainerKilled
            &&& !container.being_killed() && conflict ==> result is ErrorContainerLockOrderConflict
            &&& !container.being_killed() && !conflict && mid.prc_mp.spec_index(prc_ptr).being_killed() ==> result is ErrorProcessKilled
            &&& !container.being_killed() && !conflict && !mid.prc_mp.spec_index(prc_ptr).being_killed() && mid.thrd_mp.spec_index(thrd_ptr).being_killed() ==> result is ErrorThreadKilled
            &&& live && child_idx >= children.len() ==> result is ErrorInvalidChild
            &&& live && child_idx < children.len() && mid.ctn_mp.dom().contains(children[child_idx as int]) && mid.ctn_mp.spec_index(children[child_idx as int]).being_killed()
                ==> result is ErrorContainerKilled
        }),
{
    let children = mid.ctn_mp.spec_index(ctn_ptr).view().children.view();
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_process_projection_at(pre, prc_ptr);
    kernel_thread_projection_at(mid, thrd_ptr); kernel_container_projection_at(mid, ctn_ptr); kernel_process_projection_at(mid, prc_ptr);
    if child_idx < children.len() && mid.ctn_mp.dom().contains(children[child_idx as int]) { kernel_container_projection_at(mid, children[child_idx as int]); }
}

/// The running unmarked cpu and its container, held by the cpu since the container lock step at `mid`, and the unlocked
/// live process and thread with no syscall in progress, whose container's live child at `child_idx` is `child_ptr`, are so
/// on the projection of `mid`, where the container kill succeeds from the unlocked live container at entry `pre`.
pub(crate) proof fn kill_container_enter_pre_from_k(
    pre: &KernelK, mid: &KernelK, cpu_id: CpuId, child_idx: usize, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    child_ptr: RwLockContainerPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = pre.cpu_arr.spec_index(cpu_id).view();
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().owning_ctn == ctn_ptr
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& !pre.ctn_mp.spec_index(ctn_ptr).locked()
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& pre.prc_mp.dom().contains(prc_ptr)
        }),
        ({
            let cpu = mid.cpu_arr.spec_index(cpu_id).view();
            let container = mid.ctn_mp.spec_index(ctn_ptr);
            let process = mid.prc_mp.spec_index(prc_ptr);
            let thread = mid.thrd_mp.spec_index(thrd_ptr);
            &&& cpu.wlocked_by_thread(cpu_id)
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().owning_ctn == ctn_ptr
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& mid.ctn_mp.dom().contains(ctn_ptr)
            &&& container.wlocked_by_thread(cpu_id)
            &&& container.write_owner_u() == Some(LockOwnerId::Some(process.view_rodata().view().depth))
            &&& !container.being_killed()
            &&& mid.prc_mp.dom().contains(prc_ptr)
            &&& !process.locked()
            &&& !process.being_killed()
            &&& mid.thrd_mp.dom().contains(thrd_ptr)
            &&& !thread.locked()
            &&& !thread.being_killed()
            &&& thread.view().syscall_progress.view() is None
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& child_idx < container.view().children.view().len()
            &&& container.view().children.view()[child_idx as int] == child_ptr
            &&& mid.ctn_mp.dom().contains(child_ptr)
            &&& !mid.ctn_mp.spec_index(child_ptr).being_killed()
            &&& !mid.ctn_mp.spec_index(child_ptr).locked()
        }),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*mid);
            let cpu = u.cpu_arr[cpu_id as int];
            let container = u.ctn_mp[ctn_ptr];
            let process = u.prc_mp[prc_ptr];
            let thread = u.thrd_mp[thrd_ptr];
            &&& cpu_and_container_held(u, cpu_id)
            &&& cpu.op == mid.cpu_op.view().view()[cpu_id as int]
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& !container.being_killed
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& child_idx < container.children.len()
            &&& container.children[child_idx as int] == child_ptr
            &&& u.ctn_mp.dom().contains(child_ptr)
            &&& !u.ctn_mp[child_ptr].being_killed
            &&& u.ctn_mp[child_ptr].lock_state is Unlocked
            &&& process.depth == mid.prc_mp.spec_index(prc_ptr).view_rodata().view().depth
        }),
        kill_container_syscall_result(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*mid), cpu_id, child_idx) is Success,
{
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_process_projection_at(pre, prc_ptr);
    kernel_cpu_projection_at(mid, cpu_id); kernel_thread_projection_at(mid, thrd_ptr); kernel_process_projection_at(mid, prc_ptr);
    kernel_container_projection_at(mid, ctn_ptr); kernel_container_projection_at(mid, child_ptr);
}

/// Write-locking the process and the thread of the cpu, which holds itself and its container `ctn_ptr`, marking and
/// write-locking the container's child `child_ptr` at `child_idx`, and recording the walk of the child is the enter step.
pub(crate) proof fn kill_container_enter_step_from_u(
    pre: KernelU, locked: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, child_ptr: RwLockContainerPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ctn_ptr != child_ptr,
        ({
            let cpu = pre.cpu_arr[cpu_id as int];
            let container = pre.ctn_mp[ctn_ptr];
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            &&& cpu_and_container_held(pre, cpu_id)
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& !container.being_killed
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& child_idx < container.children.len()
            &&& container.children[child_idx as int] == child_ptr
            &&& pre.ctn_mp.dom().contains(child_ptr)
            &&& !pre.ctn_mp[child_ptr].being_killed
            &&& pre.ctn_mp[child_ptr].lock_state is Unlocked
        }),
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: pre.cpu_arr[cpu_id as int].op, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
        marked == (KernelU {
            ctn_mp: locked.ctn_mp.insert(child_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..locked.ctn_mp[child_ptr] }), ..locked
        }),
        post == (KernelU {
            thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(child_ptr, ContainerKillStage::Walk), ..marked.thrd_mp[thrd_ptr] }),
            ..marked
        }),
    ensures
        kill_container_enter_step_pre(pre, cpu_id, child_idx),
        kill_container_enter_step(pre, post, cpu_id, child_idx),
{
    reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step);
    assert_seqs_equal!(locked.cpu_arr, pre.cpu_arr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_container_progress(child_ptr, ContainerKillStage::Walk), ..pre.thrd_mp[thrd_ptr]
    }));
}

/// The container lock step from `pre` to `locked` and the enter step from `mid` to `post`, pushed since `before`: the enter
/// step alone is the partial trace of the container kill after entering, from `mid`.
pub(crate) proof fn kill_container_trace_enter_step(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, locked: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: locked }).push(KernelStep { old_u: mid, new_u: post }),
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, locked, cpu_id),
        kill_container_enter_step_pre(mid, cpu_id, child_idx),
        kill_container_enter_step(mid, post, cpu_id, child_idx),
    ensures
        kill_partial_trace(steps.view().subrange(before.len() + 1int, steps.view().len() as int), mid, cpu_id, KillCall::Container { child_idx }),
        steps.view()[before.len() as int] == (KernelStep { old_u: pre, new_u: locked }),
        steps.view()[before.len() + 1int].old_u == mid,
        kill_container_table_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_retire_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_own_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_ctn_retire_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_other_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_thread_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_reclaim_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
        kill_container_page_move_count(steps.view().subrange(before.len() + 1int, steps.view().len() as int), cpu_id) == 0,
{
    reveal(kill_partial_trace); reveal(kill_container_partial_trace); reveal(kill_container_table_count); reveal(kill_container_retire_count); reveal(kill_container_own_count);
    reveal(kill_container_ctn_retire_count); reveal(kill_container_other_count); reveal(kill_container_thread_count); reveal(kill_container_reclaim_count);
    reveal(kill_container_page_move_count);
}

/// The container lock step from `pre` to `locked` and the release step from `mid` to `post`, pushed since `before`, are the
/// complete trace of a container kill rejected after its container lock; its second section starts from `mid`.
pub(crate) proof fn kill_container_trace_release(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, locked: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize, ret: RetValueType,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: locked }).push(KernelStep { old_u: mid, new_u: post }),
        !(ret is CpuIdle || ret is ErrorContainerLockOrderConflict || ret is Success),
        ret is ErrorContainerKilled ==> !pre.ctn_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).owning_ctn).being_killed,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, locked, cpu_id),
        container_release_step_pre(mid, cpu_id),
        container_release_step(mid, post, cpu_id),
    ensures
        kill_container_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, child_idx, ret),
        second_section_state(steps.view().subrange(before.len() as int, steps.view().len() as int), pre) == mid,
{ reveal(kill_container_syscall_trace); }

/// The container lock step from `pre` to `locked` at index `n` of `entered` and the trace from entering that starts at
/// `n + 1` of `steps`, an extension of `entered`, from `mid`, are the complete trace of a container kill; its second section starts
/// from `mid`.
pub(crate) proof fn kill_container_trace_from_entered(
    entered: Seq<KernelStep>, steps: Seq<KernelStep>, n: int, pre: KernelU, locked: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize,
)
    requires
        0 <= n,
        n + 2 <= entered.len(),
        entered[n] == (KernelStep { old_u: pre, new_u: locked }),
        entered[n + 1].old_u == mid,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, locked, cpu_id),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, entered) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps),
        kill_container_entered_trace(steps.subrange(n + 1, steps.len() as int), mid, post, cpu_id, child_idx),
    ensures
        kill_container_syscall_trace(steps.subrange(n, steps.len() as int), pre, post, cpu_id, child_idx, RetValueType::Success),
        second_section_state(steps.subrange(n, steps.len() as int), pre) == mid,
{
    assert(kernel_steps_prefix_unchanged(entered, entered)) by { reveal(kernel_steps_prefix_unchanged); assert(entered.subrange(0, entered.len() as int) =~= entered); };
    assert(kernel_steps_prefix_unchanged(entered, steps));
    reveal(kernel_steps_prefix_unchanged);
    assert(steps.subrange(0, entered.len() as int)[n] == entered[n]);
    assert(steps.subrange(0, entered.len() as int)[n + 1] == entered[n + 1]);
    reveal(kill_container_syscall_trace); reveal(kill_container_entered_trace);
    let trace = steps.subrange(n, steps.len() as int);
    assert(trace.subrange(1, trace.len() as int) =~= steps.subrange(n + 1, steps.len() as int));
}

/// The unlocked and unmarked container `child_ptr` on `krnl` is an unlocked and unmarked container on the projection.
pub(crate) proof fn kill_container_mark_child_pre_from_k(krnl: &KernelK, child_ptr: RwLockContainerPtr)
    requires
        krnl.ctn_mp.dom().contains(child_ptr),
        !krnl.ctn_mp.spec_index(child_ptr).locked(),
        !krnl.ctn_mp.spec_index(child_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(child_ptr),
        kernel_k_to_kernel_u(*krnl).ctn_mp[child_ptr].lock_state is Unlocked,
        !kernel_k_to_kernel_u(*krnl).ctn_mp[child_ptr].being_killed,
{ kernel_container_projection_at(krnl, child_ptr); }

/// The unlocked and unmarked root process `root_ptr` of the target `target` on `krnl` is its unlocked and unmarked root
/// process on the projection.
pub(crate) proof fn kill_container_mark_root_pre_from_k(krnl: &KernelK, target: RwLockContainerPtr, root_ptr: RwLockProcessPtr)
    requires
        krnl.ctn_mp.dom().contains(target),
        krnl.ctn_mp.spec_index(target).view().root_prc == root_ptr,
        krnl.prc_mp.dom().contains(root_ptr),
        !krnl.prc_mp.spec_index(root_ptr).locked(),
        !krnl.prc_mp.spec_index(root_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp[target].root_prc == root_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(root_ptr),
        kernel_k_to_kernel_u(*krnl).prc_mp[root_ptr].lock_state is Unlocked,
        !kernel_k_to_kernel_u(*krnl).prc_mp[root_ptr].being_killed,
{ kernel_container_projection_at(krnl, target); kernel_process_projection_at(krnl, root_ptr); }

/// Marking and write-locking the first child `child_ptr` of the target `target` and walking the child is a middle step
/// of the container kill.
pub(crate) proof fn kill_container_mark_child_step_from_u(
    pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockContainerPtr, child_ptr: RwLockContainerPtr,
)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == target,
        kill_container_stage(pre, cpu_id) is Walk,
        0 < pre.ctn_mp[target].children.len(),
        pre.ctn_mp[target].children[0] == child_ptr,
        pre.ctn_mp.dom().contains(child_ptr),
        pre.ctn_mp[child_ptr].lock_state is Unlocked,
        !pre.ctn_mp[child_ptr].being_killed,
        marked == (KernelU {
            ctn_mp: pre.ctn_mp.insert(child_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.ctn_mp[child_ptr] }), ..pre
        }),
        post == (KernelU {
            thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(child_ptr, ContainerKillStage::Walk), ..marked.thrd_mp[thrd_ptr] }),
            ..marked
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_mark_child_step); }

/// Marking and write-locking the root process `root_ptr` of the childless target `target`, which owns processes, and
/// walking that process is a middle step of the container kill.
pub(crate) proof fn kill_container_mark_root_step_from_u(
    pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockContainerPtr, root_ptr: RwLockProcessPtr,
)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == target,
        kill_container_stage(pre, cpu_id) is Walk,
        pre.ctn_mp[target].children.len() == 0,
        !pre.ctn_mp[target].owned_prcs.is_empty(),
        pre.ctn_mp[target].root_prc == root_ptr,
        pre.prc_mp.dom().contains(root_ptr),
        pre.prc_mp[root_ptr].lock_state is Unlocked,
        !pre.prc_mp[root_ptr].being_killed,
        marked == (KernelU {
            prc_mp: pre.prc_mp.insert(root_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.prc_mp[root_ptr] }), ..pre
        }),
        post == (KernelU {
            thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU {
                syscall_progress: kill_container_progress(target, ContainerKillStage::Process { prc_ptr: root_ptr, stage: KillStage::Walk }), ..marked.thrd_mp[thrd_ptr]
            }),
            ..marked
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_mark_root_step); }

/// The killer write-holding its cpu, its cpu's container `ctn_ptr`, its process, and itself, whose progress walks
/// that container again, is so on the projection.
pub(crate) proof fn kill_container_finish_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Walk),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr
            &&& u.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.ctn_mp.dom().contains(ctn_ptr)
            &&& u.ctn_mp[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& u.prc_mp[prc_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.thrd_mp[thrd_ptr].syscall_progress == kill_container_progress(ctn_ptr, ContainerKillStage::Walk)
        }),
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
}

/// Clearing the progress and unlocking the thread, the process, the cpu's container `ctn_ptr`, and the cpu is the
/// exit step of the container kill.
pub(crate) proof fn kill_container_exit_step_from_u(
    pre: KernelU, cleared: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
        }),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp[prc_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_container_progress(ctn_ptr, ContainerKillStage::Walk),
        cleared == (KernelU { thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: None, ..pre.thrd_mp[thrd_ptr] }), ..pre }),
        post == (KernelU {
            cpu_arr: cleared.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cleared.cpu_arr[cpu_id as int].state), ..cleared.cpu_arr[cpu_id as int] }),
            ctn_mp: cleared.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..cleared.ctn_mp[ctn_ptr] }),
            prc_mp: cleared.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..cleared.prc_mp[prc_ptr] }),
            thrd_mp: cleared.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..cleared.thrd_mp[thrd_ptr] }),
            ..cleared
        }),
    ensures
        kill_container_exit_step_pre(pre, cpu_id),
        kill_container_exit_step(pre, post, cpu_id),
{
    reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..pre.thrd_mp[thrd_ptr] }));
}

/// The exit step pushed after the partial trace of the container kill that starts at `start` completes its trace from entering.
pub(crate) proof fn kill_container_trace_exit_step(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize,
)
    requires
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, KillCall::Container { child_idx }),
        kill_container_table_count(before.subrange(start, before.len() as int), cpu_id) <= 3 * process_tables_step_bound() * kill_container_retire_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_own_count(before.subrange(start, before.len() as int), cpu_id) <= (NUM_CPUS + 6) * kill_container_ctn_retire_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id) <= 3 * NUM_PAGES * kill_container_ctn_retire_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_other_count(before.subrange(start, before.len() as int), cpu_id)
            <= 2 * kill_container_retire_count(before.subrange(start, before.len() as int), cpu_id) + 35 * kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id)
                + kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: post }),
        kill_container_exit_step_pre(finish_pre, cpu_id),
        kill_container_exit_step(finish_pre, post, cpu_id),
    ensures kill_container_entered_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, child_idx),
{
    reveal(kill_partial_trace); reveal(kill_container_partial_trace); reveal(kill_container_entered_trace);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).drop_last(), before.subrange(start, before.len() as int));
}

/// A container kill rejected at the cpu or the container lock records no step.
pub(crate) proof fn kill_container_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, child_idx: usize, ret: RetValueType)
    requires
        trace.len() == 0,
        ret is CpuIdle || ret is ErrorContainerLockOrderConflict || (ret is ErrorContainerKilled && pre.ctn_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).owning_ctn).being_killed),
    ensures
        kill_container_syscall_trace(trace, pre, pre, cpu_id, child_idx, ret),
        second_section_state(trace, pre) == pre,
{ reveal(kill_container_syscall_trace); }
} // verus!
