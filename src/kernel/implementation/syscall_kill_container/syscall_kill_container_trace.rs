use vstd::prelude::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_walk_spec::{KillScope, kill_scope_progress};

verus! {
/// The killer's cpu, its process `prc_ptr`, itself `thrd_ptr`, its cpu's container, and the marked container `ctn_ptr`
/// below that container, all write-held on `krnl`, are write-locked by `cpu_id` on the projection, and the empty zombie
/// root `target` of `ctn_ptr`, which has no parent, is so on the projection.
pub(crate) proof fn kill_container_retire_root_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, target: RwLockProcessPtr,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().owned_threads.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().zombie,
        krnl.prc_mp.spec_index(target).view_rodata().view().parent is None,
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_container == ctn_ptr,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let owner = u.cpu_array[cpu_id as int].owning_container;
            let process = u.process_map[target];
            &&& u.cpu_array[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.process_map[prc_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.thread_map[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.container_map.dom().contains(owner)
            &&& u.container_map[owner].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.container_map.dom().contains(ctn_ptr)
            &&& u.container_map[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.container_map[ctn_ptr].killed
            &&& u.container_map[ctn_ptr].uppertree_seq.contains(owner)
            &&& process.children.len() == 0
            &&& process.owned_threads.len() == 0
            &&& process.zombie
            &&& process.parent is None
            &&& process.owning_container == ctn_ptr
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container;
    kernel_cpu_projection_at(krnl, cpu_id); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_process_projection_at(krnl, target);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
}

/// Retiring the empty zombie root `target` of the marked container `ctn_ptr`, which raises the container's 4K
/// quota to `quota`, and walking the container again is a middle step of the container kill.
pub(crate) proof fn kill_container_retire_root_step_from_u(
    pre: KernelU, retired: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, target: RwLockProcessPtr, quota: usize,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thread_map[thrd_ptr].syscall_progress == kill_scope_progress(KillScope::Container { container: ctn_ptr }, target, KillStage::Retire),
        pre.cpu_array[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.process_map[pre.cpu_array[cpu_id as int].current_process->Some_0].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thread_map[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        ({
            let owner_ptr = pre.cpu_array[cpu_id as int].owning_container;
            &&& pre.container_map.dom().contains(owner_ptr)
            &&& pre.container_map[owner_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.container_map[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.container_map[ctn_ptr].killed
            &&& pre.container_map[ctn_ptr].uppertree_seq.contains(owner_ptr)
        }),
        pre.process_map[target].children.len() == 0,
        pre.process_map[target].owned_threads.len() == 0,
        pre.process_map[target].zombie,
        pre.process_map[target].parent is None,
        pre.process_map[target].owning_container == ctn_ptr,
        pre.container_map[ctn_ptr].quota_4k < quota,
        ({
            let container = pre.container_map[ctn_ptr];
            retired == (KernelU {
                container_map: pre.container_map.insert(ctn_ptr, ContainerU { zombie: false, owned_processes: container.owned_processes.remove(target), quota_4k: quota, ..container }),
                process_map: pre.process_map.remove(target),
                ..pre
            })
        }),
        post == (KernelU {
            thread_map: retired.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Walk), ..retired.thread_map[thrd_ptr] }),
            ..retired
        }),
    ensures
        kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_container_retire_root_step(pre, post, cpu_id),
{ reveal(kill_process_middle_step_pre); reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); }

/// A container kill step pushed after the partial trace of the container kill that starts at `start` extends it. It adds no
/// table step when it starts at a container stage, and one retire step when it retires the target's root process.
pub(crate) proof fn kill_container_trace_push(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, step_pre: KernelU, step_post: KernelU, cpu_id: CpuId, ctx: KillCall)
    requires
        ctx is Container,
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        steps.view() == before.push(KernelStep { old_u: step_pre, new_u: step_post }),
        kill_container_middle_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id),
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
        !(kill_container_stage(step_pre, cpu_id) is Process)
            ==> kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_retire_root_step(step_pre, step_post, cpu_id)
            ==> kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_retire_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= kill_container_own_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        !kill_container_own_stage_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id) || kill_container_page_move_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id)
            ==> kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        (kill_container_middle_step_pre(step_pre, cpu_id) && !(kill_container_stage(step_pre, cpu_id) is Process))
            || (kill_container_stage(step_pre, cpu_id) is Process && kill_process_table_phase_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id))
            ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        !kill_container_own_stage_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id) || !kill_container_page_move_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id)
            || !(kill_container_stage(step_pre, cpu_id) is Pages)
            ==> kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_ctn_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_ctn_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_retire_step(step_pre, step_post, cpu_id)
            ==> kill_container_ctn_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_ctn_retire_count(before.subrange(start, before.len() as int), cpu_id) + 1,
{
    reveal(kill_partial_trace); reveal(kill_container_partial_trace); reveal(kill_container_middle_step_pre);
    let step = KernelStep { old_u: step_pre, new_u: step_post };
    trace_push_implies_kill_container_own_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_other_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_ctn_retire_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_page_move_count_step_added(before.subrange(start, before.len() as int), step, cpu_id); reveal(kill_container_move_page_step);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int), before.subrange(start, before.len() as int).push(step));
    trace_push_implies_kill_container_table_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_retire_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
}

/// A step pushed onto a nonempty trace adds one table step of the container kill exactly when it starts at a process of the
/// target in that process kill's table phase.
pub(crate) proof fn trace_push_implies_kill_container_table_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures
        kill_container_table_count(trace.push(step), cpu_id) == kill_container_table_count(trace, cpu_id)
            + if kill_container_stage(step.old_u, cpu_id) is Process && kill_process_table_phase_step(step, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_table_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one retire step of the container kill exactly when it retires a process of the
/// target.
pub(crate) proof fn trace_push_implies_kill_container_retire_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures
        kill_container_retire_count(trace.push(step), cpu_id) == kill_container_retire_count(trace, cpu_id)
            + if (kill_container_stage(step.old_u, cpu_id) is Process && kill_process_retire_step(step.old_u, step.new_u, cpu_id))
                || kill_container_retire_root_step(step.old_u, step.new_u, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_retire_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// Extending `before` to `after` adds at most as many table steps of the container kill after `start` as it adds steps.
pub(crate) proof fn steps_extended_implies_kill_container_table_count_le_len_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures
        before.len() <= after.len(),
        kill_container_table_count(after.subrange(start, after.len() as int), cpu_id) <= kill_container_table_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_table_count_le_len_added(before, shorter, start, cpu_id);
        reveal(kill_container_table_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` with steps that all start outside a process kill's table phase keeps the table count of
/// the container kill after `start`.
pub(crate) proof fn steps_extended_outside_table_phase_implies_kill_container_table_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> !kill_process_table_phase_step(after[j], cpu_id),
    ensures kill_container_table_count(after.subrange(start, after.len() as int), cpu_id) == kill_container_table_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert_seqs_equal!(shorter.subrange(0, before.len() as int), before);
        steps_extended_outside_table_phase_implies_kill_container_table_count_unchanged(before, shorter, start, cpu_id);
        reveal(kill_container_table_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` never lowers the retire count of the container kill after `start`.
pub(crate) proof fn steps_extended_implies_kill_container_retire_count_monotone(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures kill_container_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_retire_count(after.subrange(start, after.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_retire_count_monotone(before, shorter, start, cpu_id);
        reveal(kill_container_retire_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// A step pushed onto a nonempty trace adds one own-stage step of the container kill, free page moves left out, exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_own_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_container_own_count(trace.push(step), cpu_id) == kill_container_own_count(trace, cpu_id) + if kill_container_own_stage_step(step, cpu_id) && !kill_container_page_move_step(step, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_own_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one step outside the container kill's own stages and outside a process kill's table phase exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_other_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_container_other_count(trace.push(step), cpu_id)
        == kill_container_other_count(trace, cpu_id) + if !kill_container_own_stage_step(step, cpu_id) && !(kill_container_stage(step.old_u, cpu_id) is Process && kill_process_table_phase_step(step, cpu_id)) { 1nat } else { 0nat },
{ reveal(kill_container_other_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one free page move of the container kill exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_page_move_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures
        kill_container_page_move_count(trace.push(step), cpu_id)
            == kill_container_page_move_count(trace, cpu_id) + if kill_container_own_stage_step(step, cpu_id) && kill_container_page_move_step(step, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_page_move_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one container retire step exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_ctn_retire_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_container_ctn_retire_count(trace.push(step), cpu_id) == kill_container_ctn_retire_count(trace, cpu_id) + if kill_container_retire_step(step.old_u, step.new_u, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_ctn_retire_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one step taking a thread from a process of the target exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_thread_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_container_thread_count(trace.push(step), cpu_id)
        == kill_container_thread_count(trace, cpu_id) + if kill_container_stage(step.old_u, cpu_id) is Process
            && (kill_process_make_dangling_step(step.old_u, step.new_u, cpu_id) || kill_process_mark_thread_step(step.old_u, step.new_u, cpu_id)) { 1nat } else { 0nat },
{ reveal(kill_container_thread_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// A step pushed onto a nonempty trace adds one killed-thread reclaim step exactly when it is one.
pub(crate) proof fn trace_push_implies_kill_container_reclaim_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_container_reclaim_count(trace.push(step), cpu_id) == kill_container_reclaim_count(trace, cpu_id) + if kernel_u_killed_thread_reclaim_step(step.old_u, step.new_u, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_container_reclaim_count); assert_seqs_equal!(trace.push(step).drop_last(), trace); }

/// Extending `before` to `after` adds at most as many own-stage steps of the container kill after `start` as it adds steps.
pub(crate) proof fn steps_extended_implies_kill_container_own_count_le_len_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures
        before.len() <= after.len(),
        kill_container_own_count(after.subrange(start, after.len() as int), cpu_id) <= kill_container_own_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_own_count_le_len_added(before, shorter, start, cpu_id);
        reveal(kill_container_own_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` adds at most as many steps outside the container kill's own stages and table phases after `start` as it adds steps.
pub(crate) proof fn steps_extended_implies_kill_container_other_count_le_len_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures
        before.len() <= after.len(),
        kill_container_other_count(after.subrange(start, after.len() as int), cpu_id) <= kill_container_other_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_other_count_le_len_added(before, shorter, start, cpu_id);
        reveal(kill_container_other_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` never lowers the container retire count after `start`.
pub(crate) proof fn steps_extended_implies_kill_container_ctn_retire_count_monotone(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures kill_container_ctn_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_ctn_retire_count(after.subrange(start, after.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_ctn_retire_count_monotone(before, shorter, start, cpu_id);
        reveal(kill_container_ctn_retire_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` never lowers the count of threads taken from processes of the target after `start`.
pub(crate) proof fn steps_extended_implies_kill_container_thread_count_monotone(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(after.subrange(start, after.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_thread_count_monotone(before, shorter, start, cpu_id);
        reveal(kill_container_thread_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` never lowers the killed-thread reclaim count after `start`.
pub(crate) proof fn steps_extended_implies_kill_container_reclaim_count_monotone(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(after.subrange(start, after.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_container_reclaim_count_monotone(before, shorter, start, cpu_id);
        reveal(kill_container_reclaim_count);
        assert_seqs_equal!(after.subrange(start, after.len() as int).drop_last(), shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` with steps that all start outside the container kill's own stages keeps its own-stage count after
/// `start`.
pub(crate) proof fn steps_extended_outside_own_stage_implies_kill_container_own_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start < before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> !kill_container_own_stage_step(after[j], cpu_id),
    ensures kill_container_own_count(after.subrange(start, after.len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert_seqs_equal!(shorter.subrange(0, before.len() as int), before);
        steps_extended_outside_own_stage_implies_kill_container_own_count_unchanged(before, shorter, start, cpu_id);
        assert_seqs_equal!(after.subrange(start, after.len() as int), shorter.subrange(start, shorter.len() as int).push(after[after.len() - 1]));
        trace_push_implies_kill_container_own_count_step_added(shorter.subrange(start, shorter.len() as int), after[after.len() - 1], cpu_id);
    }
}

/// Extending `before` to `after` with steps that all start outside the container kill's own stages keeps its free page move count after
/// `start`.
pub(crate) proof fn steps_extended_outside_own_stage_implies_kill_container_page_move_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start < before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> !kill_container_own_stage_step(after[j], cpu_id),
    ensures kill_container_page_move_count(after.subrange(start, after.len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert_seqs_equal!(shorter.subrange(0, before.len() as int), before);
        steps_extended_outside_own_stage_implies_kill_container_page_move_count_unchanged(before, shorter, start, cpu_id);
        assert_seqs_equal!(after.subrange(start, after.len() as int), shorter.subrange(start, shorter.len() as int).push(after[after.len() - 1]));
        trace_push_implies_kill_container_page_move_count_step_added(shorter.subrange(start, shorter.len() as int), after[after.len() - 1], cpu_id);
    }
}

/// Extending `before` to `after` with steps that all start at a process of the target in its table phase keeps the count of
/// the other steps after `start`.
pub(crate) proof fn steps_extended_in_table_phase_implies_kill_container_other_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start < before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> kill_container_stage(after[j].old_u, cpu_id) is Process && kill_process_table_phase_step(after[j], cpu_id),
    ensures kill_container_other_count(after.subrange(start, after.len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert_seqs_equal!(shorter.subrange(0, before.len() as int), before);
        steps_extended_in_table_phase_implies_kill_container_other_count_unchanged(before, shorter, start, cpu_id);
        assert_seqs_equal!(after.subrange(start, after.len() as int), shorter.subrange(start, shorter.len() as int).push(after[after.len() - 1]));
        trace_push_implies_kill_container_other_count_step_added(shorter.subrange(start, shorter.len() as int), after[after.len() - 1], cpu_id);
    }
}

/// Extending `before` to `after` with killed-thread reclaim steps adds one reclaim step after `start` per added step.
pub(crate) proof fn reclaim_steps_extended_implies_kill_container_reclaim_count_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start < before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> kernel_u_killed_thread_reclaim_step(after[j].old_u, after[j].new_u, cpu_id),
    ensures kill_container_reclaim_count(after.subrange(start, after.len() as int), cpu_id) == kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert_seqs_equal!(after.subrange(start, after.len() as int), before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert_seqs_equal!(shorter.subrange(0, before.len() as int), before);
        reclaim_steps_extended_implies_kill_container_reclaim_count_added(before, shorter, start, cpu_id);
        assert_seqs_equal!(after.subrange(start, after.len() as int), shorter.subrange(start, shorter.len() as int).push(after[after.len() - 1]));
        trace_push_implies_kill_container_reclaim_count_step_added(shorter.subrange(start, shorter.len() as int), after[after.len() - 1], cpu_id);
    }
}
} // verus!
