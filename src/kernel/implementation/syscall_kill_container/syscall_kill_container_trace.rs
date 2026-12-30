use vstd::prelude::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal, assert_maps_equal, assert_maps_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::{*, kill_killer};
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
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().zombie,
        krnl.prc_mp.spec_index(target).view_rodata().view().parent is None,
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let owner = u.cpu_arr[cpu_id as int].owning_ctn;
            let process = u.prc_mp[target];
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.prc_mp[prc_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.thrd_mp[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.ctn_mp.dom().contains(owner)
            &&& u.ctn_mp[owner].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.ctn_mp.dom().contains(ctn_ptr)
            &&& u.ctn_mp[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.ctn_mp[ctn_ptr].being_killed
            &&& u.ctn_mp[ctn_ptr].uppertree_seq.contains(owner)
            &&& process.children.len() == 0
            &&& process.owned_thrds.len() == 0
            &&& process.zombie
            &&& process.parent is None
            &&& process.owning_ctn == ctn_ptr
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn;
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
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(KillScope::Container { ctn_ptr }, target, KillStage::Retire),
        pre.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp[thrd_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        ({
            let owner_ptr = pre.cpu_arr[cpu_id as int].owning_ctn;
            &&& pre.ctn_mp.dom().contains(owner_ptr)
            &&& pre.ctn_mp[owner_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.ctn_mp[ctn_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.ctn_mp[ctn_ptr].being_killed
            &&& pre.ctn_mp[ctn_ptr].uppertree_seq.contains(owner_ptr)
        }),
        pre.prc_mp[target].children.len() == 0,
        pre.prc_mp[target].owned_thrds.len() == 0,
        pre.prc_mp[target].zombie,
        pre.prc_mp[target].parent is None,
        pre.prc_mp[target].owning_ctn == ctn_ptr,
        pre.ctn_mp[ctn_ptr].quota_4k < quota,
        ({
            let container = pre.ctn_mp[ctn_ptr];
            retired == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { zombie: false, owned_prcs: container.owned_prcs.remove(target), quota_4k: quota, ..container }),
                prc_mp: pre.prc_mp.remove(target),
                ..pre
            })
        }),
        post == (KernelU {
            thrd_mp: retired.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Walk), ..retired.thrd_mp[thrd_ptr] }),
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
        == kill_container_thread_count(trace, cpu_id) + if kill_container_thread_taken_step(step, cpu_id) { 1nat } else { 0nat },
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

verus! {
/// The killer on `cpu_id` write-holding its cpu, its cpu's container, its process `prc_ptr`, itself `thrd_ptr`,
/// and the marked container `ctn_ptr` below its cpu's container satisfies the container kill's step precondition
/// on `krnl` with that container at `stage`, the container's children and processes project as they are, and its cpu
/// set, when unlocked, projects unlocked, and when write-held, projects write-locked by `cpu_id`.
pub(crate) proof fn kill_container_cpus_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, stage: ContainerKillStage,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, stage),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& kill_container_middle_step_pre(u, cpu_id)
            &&& kill_killer(u, cpu_id) == thrd_ptr
            &&& kill_container_target(u, cpu_id) == ctn_ptr
            &&& kill_container_stage(u, cpu_id) == stage
            &&& u.cpu_arr[cpu_id as int].owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& u.ctn_mp[ctn_ptr].children == krnl.ctn_mp.spec_index(ctn_ptr).view().children.view()
            &&& u.ctn_mp[ctn_ptr].owned_prcs == krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view()
            &&& !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).locked() ==> u.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked
            &&& typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set, TypedLockMode::Write)
                ==> u.ctn_mp[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id })
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn;
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    let set_ptr = krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set;
    if typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), set_ptr, TypedLockMode::Write) { krnl.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), set_ptr); }
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    reveal(kill_container_middle_step_pre);
}

/// The unlocked cpu `moved`, which is not Running and is the lowest-numbered cpu `ctn_ptr` still owns, projects so.
pub(crate) proof fn kill_container_move_cpu_pre_from_k(krnl: &KernelK, moved: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        krnl.inv(),
        forall|j: CpuId| #![trigger krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(j)]
            j < moved ==> !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(j),
        index_valid(NUM_CPUS, moved),
        krnl.cpu_arr.spec_index(moved).view().locking_thread() is None,
        !(krnl.cpu_arr.spec_index(moved).view().view().view().state is Running),
        krnl.cpu_arr.spec_index(moved).view().view().view().owning_ctn == ctn_ptr,
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr.len() == NUM_CPUS,
        ({
            let cpu = kernel_k_to_kernel_u(*krnl).cpu_arr[moved as int];
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.state is Idle || cpu.state is Off
            &&& cpu.lock_state is Unlocked
        }),
        forall|j: int| #![trigger kernel_k_to_kernel_u(*krnl).cpu_arr[j]] 0 <= j < moved ==> kernel_k_to_kernel_u(*krnl).cpu_arr[j].owning_ctn != ctn_ptr,
{ kernel_cpu_projection_at(krnl, moved); kernel_container_without_cpus_below_implies_u_cpus_below_not_owned(krnl, ctn_ptr, moved); }

/// Marking and write-locking the cpu set of the marked target `ctn_ptr`, which has no child containers and no
/// processes, and moving the kill on to its cpus is a middle step of the container kill.
pub(crate) proof fn kill_container_mark_cpu_set_step_from_u(pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Walk,
        pre.ctn_mp[ctn_ptr].children.len() == 0,
        pre.ctn_mp[ctn_ptr].owned_prcs.is_empty(),
        pre.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked,
        marked == (KernelU {
            ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..pre.ctn_mp[ctn_ptr] }), ..pre
        }),
        post == (KernelU {
            thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Cpus), ..marked.thrd_mp[thrd_ptr] }),
            ..marked
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_mark_cpu_set_step); }

/// Moving the unlocked Idle or Off cpu `moved` of the marked target `ctn_ptr` to the killer's container
/// `owner_ptr` and dropping the target's offline request for it is a middle step of the container kill.
pub(crate) proof fn kill_container_move_cpu_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, moved: CpuId)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Cpus,
        pre.ctn_mp[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.cpu_arr[cpu_id as int].owning_ctn == owner_ptr,
        owner_ptr != ctn_ptr,
        index_valid(NUM_CPUS, moved),
        pre.cpu_arr[moved as int].owning_ctn == ctn_ptr,
        forall|j: int| #![trigger pre.cpu_arr[j]] 0 <= j < moved ==> pre.cpu_arr[j].owning_ctn != ctn_ptr,
        pre.cpu_arr[moved as int].state is Idle || pre.cpu_arr[moved as int].state is Off,
        pre.cpu_arr[moved as int].lock_state is Unlocked,
        ({
            let target = pre.ctn_mp[ctn_ptr];
            &&& pre.cpu_arr.len() == NUM_CPUS
            &&& target.cpu_offline_requests.len() == NUM_CPUS
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(moved as int, CpuU { owning_ctn: owner_ptr, ..pre.cpu_arr[moved as int] }),
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_offline_requests: target.cpu_offline_requests.update(moved as int, false), ..target }),
                ..pre
            })
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{
    let target = pre.ctn_mp[ctn_ptr];
    let moved_set = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| pre.cpu_arr[i as int] != post.cpu_arr[i as int]);
    assert(moved_set =~= set![moved]);
    assert_seqs_equal!(target.cpu_offline_requests.update(moved as int, false) == Seq::new(NUM_CPUS as nat, |i: int| target.cpu_offline_requests[i] && !moved_set.contains(i as CpuId)));
    reveal(kill_container_move_cpu_step);
}

/// The marked target `ctn_ptr` owning no cpu moving the kill on to its free pages is a middle step of the
/// container kill.
pub(crate) proof fn kill_container_start_pages_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Cpus,
        pre.ctn_mp[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id }),
        forall|i: int| #![trigger pre.cpu_arr[i]] 0 <= i < NUM_CPUS ==> pre.cpu_arr[i].owning_ctn != ctn_ptr,
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Pages), ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_start_pages_step); }
} // verus!

verus! {
/// The killer on `cpu_id` write-holding its cpu, its cpu's container, its process `prc_ptr`, itself `thrd_ptr`,
/// and the marked container `ctn_ptr` below its cpu's container whose free pages it moves satisfies the container
/// kill's step precondition on `krnl` with that container at its pages, whose 4K and 2M quota are its allocators' quotas.
pub(crate) proof fn kill_container_pages_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& kill_container_middle_step_pre(u, cpu_id)
            &&& kill_killer(u, cpu_id) == thrd_ptr
            &&& kill_container_target(u, cpu_id) == ctn_ptr
            &&& kill_container_stage(u, cpu_id) is Pages
            &&& u.cpu_arr[cpu_id as int].owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& u.ctn_mp[ctn_ptr].quota_4k == krnl.allc_4k_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k).quota.view().value
            &&& u.ctn_mp[ctn_ptr].quota_2m == krnl.allc_2m_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m).quota.view().value
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn;
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    reveal(kill_container_middle_step_pre);
}

/// Moving one free page of `size`, which spans the pages `moved` of the marked container `ctn_ptr`, together with
/// one page of `size` of quota to the killer's container `owner_ptr`, a 2M page once `ctn_ptr` has no 4K quota left and a 1G
/// page once it has no 4K or 2M quota left, is a middle step of the container kill.
pub(crate) proof fn kill_container_move_page_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, moved: Set<PagePtr>, size: PageSize,
)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Pages,
        pre.cpu_arr[cpu_id as int].owning_ctn == owner_ptr,
        owner_ptr != ctn_ptr,
        moved.subset_of(pre.ctn_mp[ctn_ptr].owned_pgs),
        moved.len() == match size { PageSize::SZ4k => 1nat, PageSize::SZ2m => 512nat, PageSize::SZ1g => 512 * 512nat },
        ({
            let target = pre.ctn_mp[ctn_ptr];
            let owner = pre.ctn_mp[owner_ptr];
            &&& 0 < match size { PageSize::SZ4k => target.quota_4k, PageSize::SZ2m => target.quota_2m, PageSize::SZ1g => target.quota_1g }
            &&& size is SZ2m ==> target.quota_4k == 0
            &&& size is SZ1g ==> target.quota_4k == 0 && target.quota_2m == 0
            &&& post == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, match size {
                    PageSize::SZ4k => ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_4k: (target.quota_4k - 1) as usize, ..target },
                    PageSize::SZ2m => ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_2m: (target.quota_2m - 1) as usize, ..target },
                    PageSize::SZ1g => ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_1g: (target.quota_1g - 1) as usize, ..target },
                }).insert(owner_ptr, match size {
                    PageSize::SZ4k => ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_4k: (owner.quota_4k + 1) as usize, ..owner },
                    PageSize::SZ2m => ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_2m: (owner.quota_2m + 1) as usize, ..owner },
                    PageSize::SZ1g => ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_1g: (owner.quota_1g + 1) as usize, ..owner },
                }),
                ..pre
            })
        }),
    ensures
        kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_container_move_page_step(pre, post, cpu_id, size),
{
    let owned = pre.ctn_mp[ctn_ptr].owned_pgs;
    assert(post.ctn_mp[ctn_ptr].owned_pgs == owned.difference(moved) && owned.difference(owned.difference(moved)) =~= moved) by { reveal(kill_container_middle_step_pre); };
    reveal(kill_container_move_page_step);
}

/// The marked container `ctn_ptr` without quota of any size starting to retire is a middle step of the container
/// kill.
pub(crate) proof fn kill_container_start_retire_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Pages,
        pre.ctn_mp[ctn_ptr].quota_4k == 0,
        pre.ctn_mp[ctn_ptr].quota_2m == 0,
        pre.ctn_mp[ctn_ptr].quota_1g == 0,
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Retire), ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
    ensures
        kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        !kill_container_page_move_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_start_retire_step); reveal(kill_container_move_page_step); }
} // verus!

verus! {
/// The killer on `cpu_id` write-holding its cpu, its cpu's container, its process `prc_ptr`, itself `thrd_ptr`,
/// and the marked container `ctn_ptr` below its cpu's container it retires, which has a parent and owns no child
/// and no process, satisfies the container kill's step precondition on `krnl` with that container retiring.
pub(crate) proof fn kill_container_retire_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn != ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Retire),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        krnl.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
    ensures
        krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent is Some,
        krnl.ctn_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0),
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let target = u.ctn_mp[ctn_ptr];
            &&& kill_container_middle_step_pre(u, cpu_id)
            &&& kill_killer(u, cpu_id) == thrd_ptr
            &&& kill_container_target(u, cpu_id) == ctn_ptr
            &&& kill_container_stage(u, cpu_id) is Retire
            &&& u.cpu_arr[cpu_id as int].owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& target.children.len() == 0
            &&& target.owned_prcs.is_empty()
            &&& target.parent == krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent
            &&& u.ctn_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0)
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn;
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    container_without_children_and_processes_owns_no_threads(*krnl, ctn_ptr);
    assert(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent is Some
        && krnl.ctn_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0)) by { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr); reveal(container_children_parent_wf); };
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    reveal(kill_container_middle_step_pre);
}

/// Retiring the empty marked container `ctn_ptr` with parent `parent_ptr` from `pre`, which gives its pages to the
/// killer's container and raises that container's 4K and 2M quota by 5 and 2 to `quota_4k` and `quota_2m`, and walking
/// the parent again is a middle step of the container kill.
pub(crate) proof fn kill_container_retire_step_from_u(
    pre: KernelU, retired: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr,
    owner_ptr: RwLockContainerPtr, quota_4k: usize, quota_2m: usize,
)
    requires
        pre.ctn_mp.dom().contains(ctn_ptr),
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Retire,
        pre.cpu_arr[cpu_id as int].owning_ctn == owner_ptr,
        owner_ptr != ctn_ptr,
        pre.ctn_mp[ctn_ptr].children.len() == 0,
        pre.ctn_mp[ctn_ptr].owned_prcs.is_empty(),
        pre.ctn_mp[ctn_ptr].parent == Some(parent_ptr),
        pre.ctn_mp.dom().contains(parent_ptr),
        pre.ctn_mp[owner_ptr].quota_4k + 5 == quota_4k,
        pre.ctn_mp[owner_ptr].quota_2m + 2 == quota_2m,
        ({
            let target = pre.ctn_mp[ctn_ptr];
            retired == (KernelU {
                ctn_mp: Map::new(pre.ctn_mp.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
                    let container = pre.ctn_mp[c];
                    ContainerU {
                        children: if c == parent_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
                        subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
                        owned_pgs: if c == owner_ptr { container.owned_pgs.union(target.owned_pgs) } else { container.owned_pgs },
                        quota_4k: if c == owner_ptr { quota_4k } else { container.quota_4k },
                        quota_2m: if c == owner_ptr { quota_2m } else { container.quota_2m },
                        ..container
                    }
                }),
                ..pre
            })
        }),
        post == (KernelU {
            thrd_mp: retired.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(parent_ptr, ContainerKillStage::Walk), ..retired.thrd_mp[thrd_ptr] }),
            ..retired
        }),
    ensures
        kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_container_middle_step_pre(pre, cpu_id),
        kill_container_retire_step(pre, post, cpu_id),
{
    assert(kill_container_middle_step_pre(pre, cpu_id) && post.ctn_mp[owner_ptr].quota_4k == quota_4k && post.ctn_mp[owner_ptr].quota_2m == quota_2m) by { reveal(kill_container_middle_step_pre); };
    reveal(kill_container_retire_step);
}
} // verus!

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
