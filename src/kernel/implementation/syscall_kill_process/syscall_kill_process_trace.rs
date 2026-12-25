use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal, assert_sets_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_kill_process_spec::*;
#[cfg(verus_keep_ghost)]
use crate::reclaim_killed_thread_chain_trace::killed_thread_reclaim_partial_trace;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::{
    kill_container_partial_trace, kill_container_stage, kill_container_table_count, kill_container_retire_count, kill_container_own_count, kill_container_other_count,
    kill_container_thread_count, kill_container_reclaim_count, kill_container_page_move_count, kill_process_cut_step, kill_container_thread_taken_step,
};
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_walk_spec::{KillScope, kill_scope_progress};
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::hide_user_l4_entries_eof::hide_user_l4_entry_eof_transition_framing;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries_eof::hide_user_l4_entry_eof_transition_framing;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::hide_user_l4_entries_trace::hide_user_l4_entries_hide_step_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries_trace::hide_user_l4_entries_hide_step_from_k;

verus! {
/// The killer on `cpu_id` write-holding its cpu, its process `prc_ptr`, itself `thrd_ptr`, the marked `target`, and
/// the victim container of `scope`, if any, with its progress recording the kill of `target` at `stage` in `scope`,
/// satisfies the kill's step precondition on `krnl`. The target lies in its cpu's container in a subtree kill, and in
/// the victim container, below its cpu's container, in a container kill; so it does on the projection.
pub(crate) proof fn kill_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, scope: KillScope,
)
    requires
        container_process_wf(krnl.ctn_mp, krnl.prc_mp),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).being_killed(),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, stage),
        scope matches KillScope::Container { ctn_ptr: container } ==> krnl.ctn_mp.dom().contains(container) && typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write),
        scope is Subtree ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == container
            && krnl.ctn_mp.spec_index(container).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].owning_ctn == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_ctn == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        kill_process_middle_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kill_killer(kernel_k_to_kernel_u(*krnl), cpu_id) == thrd_ptr,
        kill_process_target(kernel_k_to_kernel_u(*krnl), cpu_id) == target,
        kill_process_stage(kernel_k_to_kernel_u(*krnl), cpu_id) == stage,
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, stage),
        scope is Subtree ==> kernel_k_to_kernel_u(*krnl).prc_mp[target].owning_ctn == kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container }
            ==> kernel_k_to_kernel_u(*krnl).prc_mp[target].owning_ctn == container
                && kernel_k_to_kernel_u(*krnl).ctn_mp[container].uppertree_seq.contains(kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].owning_ctn),
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, target, thrd_ptr, None);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); kernel_process_projection_at(krnl, prc_ptr);
    kernel_container_projection_at(krnl, krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn);
    kernel_cpu_projection_at(krnl, cpu_id); kernel_process_projection_at(krnl, target); kernel_thread_projection_at(krnl, thrd_ptr);
    if let KillScope::Container { ctn_ptr: container } = scope { krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), container); kernel_container_projection_at(krnl, container); }
    reveal(kill_process_middle_step_pre);
}

/// A cpu that is not running or is marked by a killer makes the kill return CpuIdle.
pub(crate) proof fn kill_idle_pre_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize)
    requires
        index_valid(NUM_CPUS, cpu_id),
        !(krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !krnl.cpu_arr.spec_index(cpu_id).view().being_killed()),
    ensures kill_process_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, child_idx) is CpuIdle,
{ kernel_cpu_projection_at(krnl, cpu_id); }

/// On a running unmarked cpu that runs `thrd_ptr` of `prc_ptr`, a marked process or thread, a child index past the
/// children, and a marked child each reject the kill.
pub(crate) proof fn kill_result_pre_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !krnl.cpu_arr.spec_index(cpu_id).view().being_killed(),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
    ensures
        ({
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let children = process.view().children.view();
            let result = kill_process_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, child_idx);
            &&& process.being_killed() ==> result is ErrorProcessKilled
            &&& !process.being_killed() && krnl.thrd_mp.spec_index(thrd_ptr).being_killed() ==> result is ErrorThreadKilled
            &&& !process.being_killed() && !krnl.thrd_mp.spec_index(thrd_ptr).being_killed() && child_idx >= children.len() ==> result is ErrorInvalidChild
            &&& !process.being_killed() && !krnl.thrd_mp.spec_index(thrd_ptr).being_killed() && child_idx < children.len()
                && krnl.prc_mp.dom().contains(children[child_idx as int]) && krnl.prc_mp.spec_index(children[child_idx as int]).being_killed() ==> result is ErrorProcessKilled
        }),
{
    let children = krnl.prc_mp.spec_index(prc_ptr).view().children.view();
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    if child_idx < children.len() && krnl.prc_mp.dom().contains(children[child_idx as int]) { kernel_process_projection_at(krnl, children[child_idx as int]); }
}

/// The unlocked running unmarked cpu, process, and thread with no syscall in progress, whose live child at `child_idx`
/// is `child_ptr`, are so on the projection, where the kill succeeds.
pub(crate) proof fn kill_enter_pre_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, child_ptr: RwLockProcessPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& !cpu.locked()
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& !process.locked()
            &&& !process.being_killed()
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& !thread.locked()
            &&& !thread.being_killed()
            &&& thread.view().syscall_progress.view() is None
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& child_idx < process.view().children.view().len()
            &&& process.view().children.view()[child_idx as int] == child_ptr
            &&& krnl.prc_mp.dom().contains(child_ptr)
            &&& !krnl.prc_mp.spec_index(child_ptr).being_killed()
            &&& !krnl.prc_mp.spec_index(child_ptr).locked()
        }),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let cpu = u.cpu_arr[cpu_id as int];
            let process = u.prc_mp[prc_ptr];
            let thread = u.thrd_mp[thrd_ptr];
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& child_idx < process.children.len()
            &&& process.children[child_idx as int] == child_ptr
            &&& u.prc_mp.dom().contains(child_ptr)
            &&& !u.prc_mp[child_ptr].being_killed
            &&& u.prc_mp[child_ptr].lock_state is Unlocked
        }),
        kill_process_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, child_idx) is Success,
{ kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(krnl, thrd_ptr); kernel_process_projection_at(krnl, prc_ptr); kernel_process_projection_at(krnl, child_ptr); }

/// The first child `child_ptr` of the target on `krnl` is its first child on the projection.
pub(crate) proof fn kill_mark_child_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr, child_ptr: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.dom().contains(child_ptr),
        0 < krnl.prc_mp.spec_index(target).view().children.view().len(),
        krnl.prc_mp.spec_index(target).view().children.view()[0] == child_ptr,
        !krnl.prc_mp.spec_index(child_ptr).locked(),
        !krnl.prc_mp.spec_index(child_ptr).being_killed(),
    ensures
        0 < kernel_k_to_kernel_u(*krnl).prc_mp[target].children.len(),
        kernel_k_to_kernel_u(*krnl).prc_mp[target].children[0] == child_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(child_ptr),
        kernel_k_to_kernel_u(*krnl).prc_mp[child_ptr].lock_state is Unlocked,
        !kernel_k_to_kernel_u(*krnl).prc_mp[child_ptr].being_killed,
{ kernel_process_projection_at(krnl, target); kernel_process_projection_at(krnl, child_ptr); }

/// The unlocked first thread `victim_ptr` of the childless target on `krnl`, waiting for a reply without a caller, is so on the
/// projection.
pub(crate) proof fn kill_dangling_pre_from_k(krnl: &KernelK, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.thrd_mp.dom().contains(victim_ptr),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < krnl.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        krnl.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        krnl.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        krnl.thrd_mp.spec_index(victim_ptr).view().caller is None,
        !krnl.thrd_mp.spec_index(victim_ptr).locked() || krnl.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        forall|j: int| #![trigger krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.prc_mp[target].children.len() == 0
            &&& 0 < u.prc_mp[target].owned_thrds.len()
            &&& u.prc_mp[target].owned_thrds[0] == victim_ptr
            &&& u.thrd_mp.dom().contains(victim_ptr)
            &&& u.thrd_mp[victim_ptr].state is WAITING_REPLY
            &&& u.thrd_mp[victim_ptr].caller is None
            &&& kill_process_victim_ready_to_cut(u.thrd_mp[victim_ptr], cpu_id)
        }),
{ kernel_process_projection_at(krnl, target); kernel_thread_projection_at(krnl, victim_ptr); }

/// The unlocked first thread `victim_ptr` of the childless target on `krnl`, waiting for a reply of its unlocked caller `caller_ptr` in
/// state `caller_state`, is so on the projection.
pub(crate) proof fn kill_dangling_caller_pre_from_k(krnl: &KernelK, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, caller_state: ThreadState)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.thrd_mp.dom().contains(victim_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < krnl.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        krnl.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        krnl.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        krnl.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        !krnl.thrd_mp.spec_index(victim_ptr).locked() || krnl.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        forall|j: int| #![trigger krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        krnl.thrd_mp.spec_index(caller_ptr).view().state == caller_state,
        !krnl.thrd_mp.spec_index(caller_ptr).locked() || krnl.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.prc_mp[target].children.len() == 0
            &&& 0 < u.prc_mp[target].owned_thrds.len()
            &&& u.prc_mp[target].owned_thrds[0] == victim_ptr
            &&& u.thrd_mp.dom().contains(victim_ptr)
            &&& u.thrd_mp[victim_ptr].state is WAITING_REPLY
            &&& u.thrd_mp[victim_ptr].caller == Some(caller_ptr)
            &&& kill_process_victim_ready_to_cut(u.thrd_mp[victim_ptr], cpu_id)
            &&& u.thrd_mp.dom().contains(caller_ptr)
            &&& u.thrd_mp[caller_ptr].state == caller_state
            &&& u.thrd_mp[caller_ptr].lock_state is Unlocked || u.thrd_mp[caller_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& !krnl.thrd_mp.spec_index(caller_ptr).locked() ==> u.thrd_mp[caller_ptr].lock_state is Unlocked
        }),
{ kernel_process_projection_at(krnl, target); kernel_thread_projection_at(krnl, victim_ptr); kernel_thread_projection_at(krnl, caller_ptr); }

/// The first thread `victim_ptr` of the childless target on `krnl`, not waiting for a reply, is so on the projection.
pub(crate) proof fn kill_mark_thread_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.thrd_mp.dom().contains(victim_ptr),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < krnl.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        krnl.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        !krnl.thrd_mp.spec_index(victim_ptr).view().state.is_reply_waiting(),
        !krnl.thrd_mp.spec_index(victim_ptr).locked(),
        krnl.thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.prc_mp[target].children.len() == 0
            &&& 0 < u.prc_mp[target].owned_thrds.len()
            &&& u.prc_mp[target].owned_thrds[0] == victim_ptr
            &&& u.thrd_mp.dom().contains(victim_ptr)
            &&& !u.thrd_mp[victim_ptr].state.is_reply_waiting()
            &&& u.thrd_mp[victim_ptr].lock_state is Unlocked
            &&& u.thrd_mp[victim_ptr].syscall_progress is None
        }),
{ kernel_process_projection_at(krnl, target); kernel_thread_projection_at(krnl, victim_ptr); }

/// The marked victim `victim_ptr` of the kill's target `target` that the killer on `cpu_id` write-holds with its cpu and
/// the target, recorded by the kill, in state `state`, owned by `ctn_ptr`, and waiting on `endpoint`, is the kill's
/// write-locked marked victim of its target on the projection.
pub(crate) proof fn kill_victim_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, state: ThreadState, ctn_ptr: RwLockContainerPtr,
    endpoint: Option<RwLockEndpointPtr>,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), victim_ptr, TypedLockMode::Write),
        krnl.thrd_mp.dom().contains(victim_ptr),
        krnl.thrd_mp.spec_index(victim_ptr).being_killed(),
        krnl.thrd_mp.spec_index(victim_ptr).view().state == state,
        krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(victim_ptr).view().blocking_edp_ptr == endpoint,
        kill_process_stage(kernel_k_to_kernel_u(*krnl), cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        kill_process_target(kernel_k_to_kernel_u(*krnl), cpu_id) == target,
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        state is RUNNING ==> index_valid(NUM_CPUS, state->RUNNING_cpu_id),
        state is RUNNING ==> !(krnl.cpu_op.view().view()[state->RUNNING_cpu_id as int] is InStep),
        state.is_endpoint_waiting() && endpoint is Some ==> krnl.edp_mp.dom().contains(endpoint->Some_0) && !krnl.edp_mp.spec_index(endpoint->Some_0).locked(),
    ensures
        kill_process_victim_marked(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).thrd_mp[victim_ptr].state == state,
        kernel_k_to_kernel_u(*krnl).thrd_mp[victim_ptr].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[victim_ptr].blocking_edp_ptr == endpoint,
        state is RUNNING && !krnl.cpu_arr.spec_index(state->RUNNING_cpu_id).view().locked() ==> kernel_k_to_kernel_u(*krnl).cpu_arr[state->RUNNING_cpu_id as int].lock_state is Unlocked,
        state is RUNNING ==> !(kernel_k_to_kernel_u(*krnl).cpu_arr[state->RUNNING_cpu_id as int].op is InStep),
        state.is_endpoint_waiting() && endpoint is Some ==> kernel_k_to_kernel_u(*krnl).edp_mp[endpoint->Some_0].lock_state is Unlocked,
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, target, victim_ptr, None); kernel_thread_projection_at(krnl, victim_ptr); kernel_process_projection_at(krnl, target);
    if state is RUNNING { kernel_cpu_projection_at(krnl, state->RUNNING_cpu_id); }
    if state.is_endpoint_waiting() && endpoint is Some { kernel_endpoint_projection_at(krnl, endpoint->Some_0); }
}

/// The killer's write-held cpu, process, and thread, with its progress walking its own process, are so on the
/// projection.
pub(crate) proof fn kill_finish_pre_from_k(krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        lctx.cpu_id() == cpu_id, typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_process_progress(prc_ptr, KillStage::Walk),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& u.prc_mp[prc_ptr].lock_state is WriteLocked
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& u.thrd_mp[thrd_ptr].syscall_progress == kill_process_progress(prc_ptr, KillStage::Walk)
        }),
{ write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id); }

/// The empty live target on `krnl`, whose page table is unlocked, is so on the projection.
pub(crate) proof fn kill_lock_table_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        !krnl.prc_mp.spec_index(target).view().zombie,
        krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(target).view().pt_ptr),
        !krnl.pt_mp.spec_index(krnl.prc_mp.spec_index(target).view().pt_ptr).locked(),
    ensures
        ({
            let process = kernel_k_to_kernel_u(*krnl).prc_mp[target];
            &&& process.children.len() == 0
            &&& process.owned_thrds.len() == 0
            &&& !process.zombie
            &&& process.pt is Some
            &&& process.pt->Some_0.lock_state is Unlocked
        }),
{ kernel_process_projection_at(krnl, target); kernel_pagetable_mappings_projection_at(krnl, target); }

/// The empty zombie target on `krnl` is so on the projection.
pub(crate) proof fn kill_zombie_retire_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().zombie,
    ensures
        ({
            let process = kernel_k_to_kernel_u(*krnl).prc_mp[target];
            &&& process.children.len() == 0
            &&& process.owned_thrds.len() == 0
            &&& process.zombie
        }),
{ kernel_process_projection_at(krnl, target); }

/// The empty zombie target, a child of `parent_ptr`, on `krnl` is so on the projection.
pub(crate) proof fn kill_retire_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view().children.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        krnl.prc_mp.spec_index(target).view().zombie,
        krnl.prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
    ensures
        ({
            let process = kernel_k_to_kernel_u(*krnl).prc_mp[target];
            &&& process.children.len() == 0
            &&& process.owned_thrds.len() == 0
            &&& process.zombie
            &&& process.parent == Some(parent_ptr)
        }),
{ kernel_process_projection_at(krnl, target); }

/// The live target on `krnl` is live on the projection.
pub(crate) proof fn kill_zombify_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        !krnl.prc_mp.spec_index(target).view().zombie,
    ensures !kernel_k_to_kernel_u(*krnl).prc_mp[target].zombie,
{ kernel_process_projection_at(krnl, target); }

/// The live target's page table `pagetable`, write-held by the killer `thrd_ptr` on `cpu_id` that reclaims the target at
/// `stage`, is write-locked on the projection, which shows the target's PCID and, when the killer write-holds the target's
/// IOMMU table `iommu_table`, that table write-locked.
pub(crate) proof fn kill_reclaim_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(target),
        !krnl.prc_mp.spec_index(target).view().zombie,
        krnl.prc_mp.spec_index(target).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(target).view().it_ptr == iommu_table,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        kill_process_target(kernel_k_to_kernel_u(*krnl), cpu_id) == target,
        kill_process_stage(kernel_k_to_kernel_u(*krnl), cpu_id) == stage,
    ensures
        kill_process_reclaim_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, stage),
        (kernel_k_to_kernel_u(*krnl).prc_mp[target].it is Some) == (iommu_table is Some),
        kernel_k_to_kernel_u(*krnl).prc_mp[target].pcid == krnl.prc_mp.spec_index(target).view_rodata().view().pcid,
        iommu_table matches Some(t) && typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write)
            ==> kernel_k_to_kernel_u(*krnl).prc_mp[target].it->Some_0.lock_state is WriteLocked,
        krnl.pt_mp.dom().contains(pagetable) && krnl.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() == Set::<PciBdf>::empty()
            ==> kernel_k_to_kernel_u(*krnl).prc_mp[target].pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty(),
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, target, thrd_ptr, None); kernel_process_projection_at(krnl, target);
    if let Some(t) = iommu_table {
        if typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write) {
            krnl.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), t); kernel_iommu_table_mappings_projection_at(krnl, target);
        }
    }
}

/// With no 4K, 2M or 1G mapping and no window lock in the live target's page table on `krnl`, the target's projected
/// page table has no 4K, 2M or 1G mapping and no window lock.
pub(crate) proof fn kill_table_unmapped_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr)
    requires
        krnl.inv(),
        krnl.prc_mp.dom().contains(target),
        !krnl.prc_mp.spec_index(target).view().zombie,
        krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(target).view().pt_ptr),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(target).view().pt_ptr).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(target).view().pt_ptr).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(target).view().pt_ptr).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(target).view().pt_ptr).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp[target].pt is Some,
        ({
            let pagetable = kernel_k_to_kernel_u(*krnl).prc_mp[target].pt->Some_0;
            &&& pagetable.mapping_4k == Map::<VAddr, MapEntry>::empty() && pagetable.mapping_2m == Map::<VAddr, MapEntry>::empty() && pagetable.mapping_1g == Map::<VAddr, MapEntry>::empty()
            &&& pagetable.pt_window_locks == Map::<WindowVa, LockStateU>::empty()
        }),
{
    kernel_process_projection_at(krnl, target);
    let pagetable = kernel_k_to_kernel_u(*krnl).prc_mp[target].pt->Some_0;
}

/// With no 4K leaf in the live target's IOMMU table on `krnl`, its projected IOMMU table has no 4K mapping.
pub(crate) proof fn kill_iommu_unmapped_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr)
    requires
        krnl.inv(),
        krnl.prc_mp.dom().contains(target),
        !krnl.prc_mp.spec_index(target).view().zombie,
        krnl.prc_mp.spec_index(target).view().it_ptr is Some,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger krnl.it_mp.spec_index(krnl.prc_mp.spec_index(target).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !krnl.it_mp.spec_index(krnl.prc_mp.spec_index(target).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp[target].it is Some,
        iommu_table_4k_empty(kernel_k_to_kernel_u(*krnl).prc_mp[target].it->Some_0),
{ kernel_iommu_table_4k_unmapped_projection_at(krnl, target); }

/// The target, owned by `ctn_ptr` on `krnl`, is owned by it on the projection.
pub(crate) proof fn kill_refund_pre_from_k(krnl: &KernelK, target: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr)
    requires
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
    ensures kernel_k_to_kernel_u(*krnl).prc_mp[target].owning_ctn == ctn_ptr,
{ kernel_process_projection_at(krnl, target); }

/// Write-locking the cpu, the process, and the thread, marking and write-locking the live child at `child_idx`, and
/// recording the walk of that child is the enter step on `pre`/`post`.
pub(crate) proof fn kill_enter_step_from_u(
    pre: KernelU, locked: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    child_ptr: RwLockProcessPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        prc_ptr != child_ptr,
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& child_idx < process.children.len()
            &&& process.children[child_idx as int] == child_ptr
            &&& pre.prc_mp.dom().contains(child_ptr)
            &&& !pre.prc_mp[child_ptr].being_killed
            &&& pre.prc_mp[child_ptr].lock_state is Unlocked
        },
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
        marked == (KernelU { prc_mp: locked.prc_mp.insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..locked.prc_mp[child_ptr] }), ..locked }),
        post == (KernelU { thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_process_progress(child_ptr, KillStage::Walk), ..marked.thrd_mp[thrd_ptr] }), ..marked }),
    ensures
        kill_process_enter_step_pre(pre, cpu_id, child_idx),
        kill_process_enter_step(pre, post, cpu_id, child_idx),
{
    reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_process_progress(child_ptr, KillStage::Walk), ..pre.thrd_mp[thrd_ptr] }));
}

/// Marking and write-locking the first child `child_ptr` of the target and recording its walk is a middle step.
pub(crate) proof fn kill_mark_child_step_from_u(pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, child_ptr: RwLockProcessPtr, scope: KillScope)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        0 < pre.prc_mp[target].children.len(),
        pre.prc_mp[target].children[0] == child_ptr,
        pre.prc_mp.dom().contains(child_ptr),
        pre.prc_mp[child_ptr].lock_state is Unlocked,
        !pre.prc_mp[child_ptr].being_killed,
        marked == (KernelU { prc_mp: pre.prc_mp.insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.prc_mp[child_ptr] }), ..pre }),
        post == (KernelU { thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, child_ptr, KillStage::Walk), ..marked.thrd_mp[thrd_ptr] }), ..marked }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_mark_child_step); }

/// The first thread `victim_ptr` of the childless target on `snap`, waiting for a reply, unlocked or write-locked by `cpu_id`, with
/// descriptor `index` holding an endpoint that `after` clears, is so on the projections.
pub(crate) proof fn kill_waiting_victim_descriptor_pre_from_k(snap: &KernelK, after: &KernelK, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, index: EndpointIdx)
    requires
        snap.prc_mp.dom().contains(target),
        snap.thrd_mp.dom().contains(victim_ptr),
        after.thrd_mp.dom().contains(victim_ptr),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        snap.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < snap.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        snap.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        snap.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !snap.thrd_mp.spec_index(victim_ptr).locked() || snap.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        snap.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[index as int] is Some,
        after.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[index as int] is None,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*snap);
            &&& u.prc_mp[target].children.len() == 0
            &&& 0 < u.prc_mp[target].owned_thrds.len()
            &&& u.prc_mp[target].owned_thrds[0] == victim_ptr
            &&& u.thrd_mp.dom().contains(victim_ptr)
            &&& u.thrd_mp[victim_ptr].state is WAITING_REPLY
            &&& u.thrd_mp[victim_ptr].lock_state is Unlocked || u.thrd_mp[victim_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& kernel_k_to_kernel_u(*after).thrd_mp[victim_ptr].edp_descriptors != u.thrd_mp[victim_ptr].edp_descriptors
        }),
{ kernel_process_projection_at(snap, target); kernel_thread_projection_at(snap, victim_ptr); kernel_thread_projection_at(after, victim_ptr); }

/// The killer write-locking, or keeping write-locked, the first thread `victim_ptr` of the childless target, waiting for a reply, and
/// dropping one of its descriptors is a middle step, which extends the partial trace `before` to `steps`.
pub(crate) proof fn kill_trace_push_waiting_victim_descriptor_dropped(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, trace_pre: KernelU, ctx: KillCall, pre: KernelU, held: KernelU, post: KernelU, cpu_id: CpuId,
    target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr,
)
    requires
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), trace_pre, cpu_id, ctx),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        kill_process_middle_step_pre(held, cpu_id),
        kill_killer(held, cpu_id) != victim_ptr,
        kill_process_target(held, cpu_id) == target,
        kill_process_stage(held, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp[victim_ptr].state is WAITING_REPLY,
        pre.thrd_mp[victim_ptr].lock_state is Unlocked || pre.thrd_mp[victim_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        post.thrd_mp[victim_ptr].edp_descriptors != pre.thrd_mp[victim_ptr].edp_descriptors,
        held == (KernelU { thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[victim_ptr] }), ..pre }),
        kernel_u_killed_thread_descriptor_dropped(held, post, cpu_id) || kernel_u_killed_thread_last_descriptor_released(held, post, cpu_id)
            || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(held, post, cpu_id),
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), trace_pre, cpu_id, ctx),
        kill_steps_added_outside_tables(before, steps.view(), start, cpu_id, 1),
{
    assert(kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id)) by { reveal(kill_process_middle_step_pre); reveal(kill_process_waiting_victim_descriptor_dropped_step); };
    assert(kill_process_stage(pre, cpu_id) is Walk) by { reveal(kill_process_middle_step_pre); assert(pre.thrd_mp[kill_killer(pre, cpu_id)] == held.thrd_mp[kill_killer(held, cpu_id)]); };
    kill_trace_push(steps, before, start, trace_pre, pre, post, cpu_id, ctx);
}

/// The first thread `victim_ptr` of the childless target, waiting for a reply and unlocked, leaving the target as a dangling thread
/// is a middle step.
pub(crate) proof fn kill_dangling_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp[victim_ptr].state is WAITING_REPLY,
        pre.thrd_mp[victim_ptr].caller is None,
        kill_process_victim_ready_to_cut(pre.thrd_mp[victim_ptr], cpu_id),
        ({
            let process = pre.prc_mp[target];
            let victim = pre.thrd_mp[victim_ptr];
            post == (KernelU {
                prc_mp: pre.prc_mp.insert(target, kill_process_absorb_thread(process, victim_ptr, victim)),
                thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }),
                ..pre
            })
        }),
    ensures
        kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_process_make_dangling_step(pre, post, cpu_id),
{ reveal(kill_process_make_dangling_step); }

/// The first thread `victim_ptr` of the childless target, waiting unlocked for the reply of its unlocked live caller `caller_ptr`,
/// leaving the target as a dangling thread without a caller while that caller is scheduled on shard `cpu_id` of its container is a
/// middle step.
pub(crate) proof fn kill_dangling_caller_woken_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp[victim_ptr].state is WAITING_REPLY,
        pre.thrd_mp[victim_ptr].caller == Some(caller_ptr),
        kill_process_victim_ready_to_cut(pre.thrd_mp[victim_ptr], cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp[caller_ptr].state is WAITING_REPLY,
        pre.thrd_mp[caller_ptr].lock_state is Unlocked,
        ({
            let process = pre.prc_mp[target];
            let thread = pre.thrd_mp[victim_ptr];
            let caller = pre.thrd_mp[caller_ptr];
            let container = pre.ctn_mp[caller.owning_ctn];
            &&& pre.ctn_mp.dom().contains(caller.owning_ctn)
            &&& post == (KernelU {
                ctn_mp: pre.ctn_mp.insert(caller.owning_ctn, ContainerU {
                    run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
                }),
                prc_mp: pre.prc_mp.insert(target, ProcessU {
                    owned_thrds: process.owned_thrds.remove_value(victim_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                    quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
                }),
                thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }).insert(caller_ptr, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
                }),
                ..pre
            })
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id), kill_process_cut_step(pre, post, cpu_id),
{ reveal(kill_process_dangling_caller_woken_step); }

/// The kill's step precondition on the view `held`, which shows the victim `victim_ptr` and the thread `caller_ptr` write-locked by
/// `cpu_id` where the view `pre` may show them unlocked, holds on `pre`, with the same killer, target, stage, and refund process.
pub(crate) proof fn kill_held_threads_step_pre_from_u(pre: KernelU, held: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        kill_process_middle_step_pre(held, cpu_id),
        kill_killer(held, cpu_id) != victim_ptr,
        kill_killer(held, cpu_id) != caller_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        held == (KernelU {
            thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[victim_ptr] })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[caller_ptr] }),
            ..pre
        }),
    ensures
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == kill_killer(held, cpu_id),
        kill_process_target(pre, cpu_id) == kill_process_target(held, cpu_id),
        kill_process_stage(pre, cpu_id) == kill_process_stage(held, cpu_id),
        kill_process_refund_process(pre, cpu_id) == kill_process_refund_process(held, cpu_id),
{ reveal(kill_process_middle_step_pre); }

/// The killer write-locking the dangling caller `caller_ptr` of the first thread `victim_ptr` of the childless target, waiting for a
/// reply and ready to cut, and the victim if not yet held, is a middle step.
pub(crate) proof fn kill_lock_dead_caller_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp[victim_ptr].state is WAITING_REPLY,
        pre.thrd_mp[victim_ptr].caller == Some(caller_ptr),
        kill_process_victim_ready_to_cut(pre.thrd_mp[victim_ptr], cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp[caller_ptr].state is DANGLING,
        pre.thrd_mp[caller_ptr].lock_state is Unlocked,
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[victim_ptr] })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[caller_ptr] }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_lock_dead_caller_step); }

/// The first thread `victim_ptr` of the childless target, ready to cut and waiting for the reply of its dangling caller `caller_ptr`,
/// both write-locked by `cpu_id` in `held`, dropping that caller, which is freed (`committed`), and then leaving the target, which
/// absorbs its quota, as an unlocked dangling thread is a middle step. The killer `thrd_ptr` of process `prc_ptr` kills in `scope`,
/// whose refund process `refund` is not the target.
pub(crate) proof fn kill_dangling_caller_freed_step_from_u(
    pre: KernelU, held: KernelU, committed: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr,
    victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, refund: Option<RwLockProcessPtr>, scope: KillScope,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        kill_process_refund_process(pre, cpu_id) == kill_process_refund_process(held, cpu_id),
        kill_killer(held, cpu_id) == thrd_ptr,
        held.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        held.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, KillStage::Walk),
        scope is Subtree ==> refund == Some(prc_ptr),
        scope is Container ==> refund is None,
        prc_ptr != target,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp[victim_ptr].state is WAITING_REPLY,
        pre.thrd_mp[victim_ptr].caller == Some(caller_ptr),
        kill_process_victim_ready_to_cut(pre.thrd_mp[victim_ptr], cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp[caller_ptr].state is DANGLING,
        pre.thrd_mp[caller_ptr].lock_state is Unlocked || pre.thrd_mp[caller_ptr].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        held == (KernelU {
            thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[victim_ptr] })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[caller_ptr] }),
            ..pre
        }),
        ({
            let cut = KernelU { thrd_mp: held.thrd_mp.insert(victim_ptr, ThreadU { caller: None, ..held.thrd_mp[victim_ptr] }), ..held };
            committed == kernel_u_dead_thread_freed(cut, caller_ptr, refund)
        }),
        ({
            let process = committed.prc_mp[target];
            let thread = committed.thrd_mp[victim_ptr];
            &&& committed.prc_mp.dom().contains(target)
            &&& committed.thrd_mp.dom().contains(victim_ptr)
            &&& post == (KernelU {
                prc_mp: committed.prc_mp.insert(target, ProcessU {
                    owned_thrds: process.owned_thrds.remove_value(victim_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                    quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
                }),
                thrd_mp: committed.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }),
                ..committed
            })
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id), kill_process_cut_step(pre, post, cpu_id),
{
    reveal(kill_process_dangling_caller_freed_step);
    let victim = pre.thrd_mp[victim_ptr];
    let cut = KernelU {
        prc_mp: pre.prc_mp.insert(target, kill_process_absorb_thread(pre.prc_mp[target], victim_ptr, victim)),
        thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }),
        ..pre
    };
    let freed = kernel_u_dead_thread_freed(cut, caller_ptr, refund);
    assert_maps_equal!(post.thrd_mp, freed.thrd_mp);
    assert_maps_equal!(post.prc_mp, freed.prc_mp);
    assert_maps_equal!(post.ctn_mp, freed.ctn_mp);
}

/// Marking and write-locking the first thread `victim_ptr` of the childless target, not waiting for a reply, and
/// recording it is a middle step.
pub(crate) proof fn kill_mark_thread_step_from_u(
    pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, scope: KillScope,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        0 < pre.prc_mp[target].owned_thrds.len(),
        pre.prc_mp[target].owned_thrds[0] == victim_ptr,
        pre.thrd_mp.dom().contains(victim_ptr),
        !pre.thrd_mp[victim_ptr].state.is_reply_waiting(),
        pre.thrd_mp[victim_ptr].lock_state is Unlocked,
        pre.thrd_mp[victim_ptr].syscall_progress is None,
        victim_ptr != thrd_ptr,
        marked == (KernelU { thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.thrd_mp[victim_ptr] }), ..pre }),
        post == (KernelU {
            thrd_mp: marked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Thread { thrd_ptr: victim_ptr }), ..marked.thrd_mp[thrd_ptr] }),
            ..marked
        }),
    ensures
        kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_process_mark_thread_step(pre, post, cpu_id),
{ reveal(kill_process_mark_thread_step); }

/// The recorded victim leaving shard `shard` of its container's scheduler and becoming killed is a middle step.
pub(crate) proof fn kill_process_kill_scheduled_victim_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, shard: CpuId)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state == (ThreadState::SCHEDULED { cpu_id: shard }),
        pre.thrd_mp[victim_ptr].owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        ({
            let container = pre.ctn_mp[ctn_ptr];
            post == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU {
                    run_queues: container.run_queues.update(shard as int, container.run_queues[shard as int].remove_value(victim_ptr)), ..container
                }),
                thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, pending_ret: None, fp: None, ..pre.thrd_mp.spec_index(victim_ptr) }),
                ..pre
            })
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_kill_scheduled_victim_step); }

/// The recorded victim leaving the queue of the endpoint `edp_ptr` it waits on and becoming killed is a middle step.
pub(crate) proof fn kill_process_kill_waiting_victim_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state.is_endpoint_waiting(),
        pre.thrd_mp[victim_ptr].blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.edp_mp[edp_ptr].lock_state is Unlocked,
        post == (KernelU {
            edp_mp: pre.edp_mp.insert(edp_ptr, EndpointU { queue: pre.edp_mp[edp_ptr].queue.remove_value(victim_ptr), ..pre.edp_mp[edp_ptr] }),
            thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, blocking_edp_ptr: None, fp: None, ..pre.thrd_mp.spec_index(victim_ptr) }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_kill_waiting_victim_step); }

/// Write-locking and marking the remote cpu `remote_cpu_id` that runs the recorded victim is a middle step.
pub(crate) proof fn kill_process_mark_running_victim_cpu_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        index_valid(NUM_CPUS, remote_cpu_id),
        remote_cpu_id != cpu_id,
        pre.cpu_arr[remote_cpu_id as int].lock_state is Unlocked,
        !(pre.cpu_arr[remote_cpu_id as int].op is InStep),
        post == (KernelU {
            cpu_arr: pre.cpu_arr.update(remote_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.cpu_arr[remote_cpu_id as int] }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_mark_running_victim_cpu_step); }

/// The remote cpu `remote_cpu_id` that the killer on `cpu_id` write-holds and marked, outside a kernel step, is so on the
/// projection.
pub(crate) proof fn kill_running_victim_cpu_held_pre_from_k(krnl: &KernelK, cpu_id: CpuId, remote_cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, remote_cpu_id),
        krnl.cpu_arr.spec_index(remote_cpu_id).view().locking_thread() is Write,
        krnl.cpu_arr.spec_index(remote_cpu_id).view().locking_thread()->Write_thrd_id == cpu_id,
        krnl.cpu_arr.spec_index(remote_cpu_id).view().being_killed(),
        !(krnl.cpu_op.view().view()[remote_cpu_id as int] is InStep),
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr[remote_cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        kernel_k_to_kernel_u(*krnl).cpu_arr[remote_cpu_id as int].being_killed,
        !(kernel_k_to_kernel_u(*krnl).cpu_arr[remote_cpu_id as int].op is InStep),
{ kernel_cpu_projection_at(krnl, remote_cpu_id); }

/// Forcing the remote cpu `remote_cpu_id` that runs the recorded victim, and that the killer write-holds and marked, from
/// running to idle is a middle step.
pub(crate) proof fn kill_process_kill_running_victim_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        index_valid(NUM_CPUS, remote_cpu_id),
        remote_cpu_id != cpu_id,
        pre.cpu_arr[remote_cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.cpu_arr[remote_cpu_id as int].being_killed,
        !(pre.cpu_arr[remote_cpu_id as int].op is InStep),
        post == (KernelU {
            cpu_arr: pre.cpu_arr.update(remote_cpu_id as int, CpuU {
                lock_state: LockStateU::Unlocked, being_killed: false, state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[remote_cpu_id as int]
            }),
            thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, fp: None, ..pre.thrd_mp.spec_index(victim_ptr) }),
            cpu_tlb: post.cpu_tlb,
            ..pre
        }),
        kernel_u_cpu_tlbs_noncurrent_dropped(post, pre.cpu_tlb, remote_cpu_id, KERNEL_DEFAULT_PCID),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_kill_running_victim_step); }

/// The recorded victim, a zombie, becoming killed is a middle step.
pub(crate) proof fn kill_process_kill_zombie_victim_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_ptr: RwLockThreadPtr)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state is ZOMBIE,
        post == (KernelU { thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, ..pre.thrd_mp[victim_ptr] }), ..pre }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_kill_zombie_victim_step); }

/// The killed recorded victim leaving the target, which absorbs its quota, and the kill walking the target again is a
/// middle step.
pub(crate) proof fn kill_unlink_step_from_u(
    pre: KernelU, left: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, scope: KillScope,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_victim_marked(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) == (KillStage::Thread { thrd_ptr: victim_ptr }),
        pre.thrd_mp[victim_ptr].state is KILLED,
        thrd_ptr != victim_ptr,
        ({
            let process = pre.prc_mp[target];
            let victim = pre.thrd_mp[victim_ptr];
            left == (KernelU {
                prc_mp: pre.prc_mp.insert(target, kill_process_absorb_thread(process, victim_ptr, victim)),
                thrd_mp: pre.thrd_mp.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }),
                ..pre
            })
        }),
        post == (KernelU { thrd_mp: left.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Walk), ..left.thrd_mp[thrd_ptr] }), ..left }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_unlink_step); }

/// Clearing the progress of the killer, which walks its own process again, and unlocking it, its process, and its cpu is
/// the exit step on `pre`/`post`.
pub(crate) proof fn kill_exit_step_from_u(pre: KernelU, cleared: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
        }),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp[prc_ptr].lock_state is WriteLocked,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp[thrd_ptr].lock_state is WriteLocked,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_process_progress(prc_ptr, KillStage::Walk),
        cleared == (KernelU { thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: None, ..pre.thrd_mp[thrd_ptr] }), ..pre }),
        post == (KernelU {
            cpu_arr: cleared.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cleared.cpu_arr[cpu_id as int].state), ..cleared.cpu_arr[cpu_id as int] }),
            prc_mp: cleared.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..cleared.prc_mp[prc_ptr] }),
            thrd_mp: cleared.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..cleared.thrd_mp[thrd_ptr] }),
            ..cleared
        }),
    ensures
        kill_process_exit_step_pre(pre, cpu_id),
        kill_process_exit_step(pre, post, cpu_id),
{
    reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..pre.thrd_mp[thrd_ptr] }));
}

/// Write-locking the page table `pagetable` of the empty live target from `pre` to `post`, recording that nothing is flushed
/// yet, and then listing cpus stale for the table (`stale`), is a middle step.
pub(crate) proof fn kill_lock_table_step_from_k(
    pre: &KernelK, post: &KernelK, stale: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, pagetable: RwLockPageTableRoot,
    scope: KillScope,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        typed_lock_maps_aligned(post, lctx),
        lctx.cpu_id() == cpu_id,
        kill_process_middle_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kill_killer(kernel_k_to_kernel_u(*pre), cpu_id) == thrd_ptr,
        kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(kernel_k_to_kernel_u(*pre), cpu_id)),
        kill_process_target(kernel_k_to_kernel_u(*pre), cpu_id) == target,
        kill_process_stage(kernel_k_to_kernel_u(*pre), cpu_id) is Walk,
        ({
            let process = kernel_k_to_kernel_u(*pre).prc_mp[target];
            &&& process.children.len() == 0
            &&& process.owned_thrds.len() == 0
            &&& !process.zombie
            &&& process.pt is Some
            &&& process.pt->Some_0.lock_state is Unlocked
        }),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().pt_ptr == pagetable,
        *post == (KernelK { pt_mp: post.pt_mp, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).view().higher == pre.pt_mp.spec_index(p).view().higher
            &&& p != pagetable ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
        },
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, KillStage::Reclaim { flushed: false }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        *stale == (KernelK { pt_mp: stale.pt_mp, ..*post }),
        kernel_k_to_kernel_u(*stale) == (KernelU { cpu_tlb: cpu_tlb_to_u(*stale), ..kernel_k_to_kernel_u(*post) }),
    ensures kill_process_middle_step(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*stale) }, cpu_id),
{
    kernel_pagetable_write_locked_and_progress_changed_implies_u_step(pre, post, lctx, cpu_id, target, pagetable, thrd_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(post, stale);
    reveal(kill_process_lock_table_step);
}

/// Dropping every 4K, 2M and 1G mapping and every window lock under the L4 entry `l4i` from the target's write-locked page
/// table before the flush, and nothing else, is a middle step.
pub(crate) proof fn kill_table_hidden_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr, l4i: L4Index)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_target(pre, cpu_id) == target,
        kill_process_reclaim_step_pre(pre, cpu_id, KillStage::Reclaim { flushed: false }),
        ({
            let table = pre.prc_mp[target].pt->Some_0;
            &&& forall|va: VAddr| #![trigger table.mapping_4k.dom().contains(va)] table.mapping_4k.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|va: VAddr| #![trigger table.mapping_2m.dom().contains(va)] table.mapping_2m.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|va: VAddr| #![trigger table.mapping_1g.dom().contains(va)] table.mapping_1g.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|w: WindowVa| #![trigger table.pt_window_locks.dom().contains(w)] table.pt_window_locks.dom().contains(w) ==> l4i <= spec_v2l4index(w.va)
        }),
        ({
            let table = pre.prc_mp[target].pt->Some_0;
            post == (KernelU {
                prc_mp: pre.prc_mp.insert(target, ProcessU {
                    pt: if pre.prc_mp[target].pt is Some {
                        Some(PageTableU {
                            mapping_4k: table.mapping_4k.remove_keys(table.mapping_4k.dom().filter(|va: VAddr| spec_v2l4index(va) == l4i)),
                            mapping_2m: table.mapping_2m.remove_keys(table.mapping_2m.dom().filter(|va: VAddr| spec_v2l4index(va) == l4i)),
                            mapping_1g: table.mapping_1g.remove_keys(table.mapping_1g.dom().filter(|va: VAddr| spec_v2l4index(va) == l4i)),
                            pt_window_locks: table.pt_window_locks.remove_keys(table.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i)),
                            ..table
                        })
                    } else {
                        None
                    },
                    ..pre.prc_mp[target]
                }),
                ..pre
            })
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{
    reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
    let o = pre.prc_mp[target].pt->Some_0;
    let n = post.prc_mp[target].pt->Some_0;
    assert_maps_equal!(n.mapping_4k, o.mapping_4k.restrict(n.mapping_4k.dom()));
    assert_maps_equal!(n.mapping_2m, o.mapping_2m.restrict(n.mapping_2m.dom()));
    assert_maps_equal!(n.mapping_1g, o.mapping_1g.restrict(n.mapping_1g.dom()));
    assert_maps_equal!(n.pt_window_locks, o.pt_window_locks.restrict(n.pt_window_locks.dom()));
}

/// Recording the flush of the target's PCID is a middle step.
pub(crate) proof fn kill_record_flush_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, scope: KillScope)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_flush_step_pre(pre, cpu_id),
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Reclaim { flushed: true }), ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_record_flush_step); }

/// Releasing the PCI functions of the page table `pagetable` of the live target, reclaimed and flushed, from `pre` to `post`
/// is a visible middle step once its user mappings and window locks are gone. Up to `mid`, the root-table lock and, when the target has the IOMMU table `iommu_table`, that
/// table's write lock are taken, and each function of the array is detached while the table drops its DID; from `mid`, each
/// function of the array becomes unowned and the array empties. A target holding no function only write-locks its IOMMU table.
pub(crate) proof fn kill_unown_step_from_k(
    pre: &KernelK, mid: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, target: RwLockProcessPtr, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>,
)
    requires
        pre.inv(),
        kill_process_middle_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kill_process_target(kernel_k_to_kernel_u(*pre), cpu_id) == target,
        kill_process_reclaim_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, KillStage::Reclaim { flushed: true }),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(target).view().it_ptr == iommu_table,
        iommu_table matches Some(t) ==> pre.it_mp.spec_index(t).locking_thread() is None,
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() != Set::<PciBdf>::empty() || iommu_table is Some,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        typed_lock_maps_aligned(post, lctx),
        lctx.cpu_id() == cpu_id,
        iommu_table matches Some(t) ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write),
        *mid == (KernelK { irt: mid.irt, iommu_tlb: mid.iommu_tlb, it_mp: mid.it_mp, ..*pre }),
        mid.irt.view().owners() == pre.irt.view().owners(),
        iommu_table is None ==> mid.irt.view().iommu_roots() == pre.irt.view().iommu_roots() && mid.it_mp == pre.it_mp && mid.iommu_tlb == pre.iommu_tlb,
        iommu_table matches Some(t) ==> {
            &&& forall|b: usize, d: usize, f: usize| #![trigger mid.irt.view().spec_index_iommu_root(b, d, f)] pci_bdf_valid(b, d, f) ==> mid.irt.view().spec_index_iommu_root(b, d, f)
                == if pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom().contains((b, d, f)) { None } else { pre.irt.view().spec_index_iommu_root(b, d, f) }
            &&& mid.it_mp.unchanged_except(&pre.it_mp, t)
            &&& mid.it_mp.spec_index(t).view() == (IommuTable { did: None, ..pre.it_mp.spec_index(t).view() })
            &&& pre.it_mp.spec_index(t).view().did matches Some(d) ==> mid.iommu_tlb.view() == pre.iommu_tlb.view().insert(d, SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
            &&& pre.it_mp.spec_index(t).view().did is None ==> mid.iommu_tlb.view() == pre.iommu_tlb.view()
        },
        *post == (KernelK { irt: post.irt, pt_mp: post.pt_mp, ..*mid }),
        post.irt.view().iommu_roots() == mid.irt.view().iommu_roots(),
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() == Set::<PciBdf>::empty() ==> mid.irt == pre.irt && post.irt == mid.irt,
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() != Set::<PciBdf>::empty()
            ==> post.irt.view().owners() == pci_owners_after_release(mid.irt.view().owners(), mid.pt_mp.spec_index(pagetable).view().higher.pci.view().dom()),
        post.pt_mp.unchanged_except(&mid.pt_mp, pagetable),
        post.pt_mp.spec_index(pagetable).locking_thread() == mid.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { pci: post.pt_mp.spec_index(pagetable).view().higher.pci, ..mid.pt_mp.spec_index(pagetable).view().higher }),
        post.pt_mp.spec_index(pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
    ensures
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
        kill_process_middle_step(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }, cpu_id),
{
    kill_table_unmapped_pre_from_k(pre, target);
    kernel_pci_functions_released_implies_u_step(pre, post, lctx, cpu_id, target, pagetable, iommu_table, mid.irt.view()); reveal(kill_process_unown_functions_step);
}

/// Removing or hiding the 4K leaf `iova` of the target's write-locked IOMMU table after the flush is a middle step; the
/// kill's step precondition, read on `post`, ignores that leaf.
pub(crate) proof fn kill_iommu_leaf_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr, iova: VAddr)
    requires
        kill_process_middle_step_pre(post, cpu_id),
        kill_process_target(post, cpu_id) == target,
        kill_process_reclaim_step_pre(post, cpu_id, KillStage::Reclaim { flushed: true }),
        pre.prc_mp.dom().contains(target),
        kernel_u_process_iommu_leaf_removed(pre, post, target),
        post == (KernelU {
            prc_mp: pre.prc_mp.insert(target, ProcessU {
                it: Some(PageTableU { mapping_4k: pre.prc_mp[target].it->Some_0.mapping_4k.remove(iova), ..pre.prc_mp[target].it->Some_0 }),
                ..pre.prc_mp[target]
            }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_iommu_leaf_step); reveal(kill_process_middle_step_pre); }

/// A direct refund during a process kill credits the killer's process in the target's container.
pub(crate) proof fn kill_direct_refund_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, size: PageSize)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_process_stage(pre, cpu_id) == (KillStage::Reclaim { flushed: true }) || kill_process_stage(pre, cpu_id) is Retire,
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.thrd_mp[kill_killer(pre, cpu_id)].syscall_progress->Some_0 is KillProcess,
        pre.prc_mp[kill_process_target(pre, cpu_id)].owning_ctn == pre.prc_mp[prc_ptr].owning_ctn,
        kernel_u_process_quota_increased(pre, post, prc_ptr, size),
        post.ctn_mp == pre.ctn_mp,
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_refund_step); }

/// The direct refund step from the projection of `krnl` to `post_u`, which moves only the killer's pending `size` refund to
/// its process `prc_ptr` while the process kill holds its cpu, process, thread, and target at `stage`, after the flush is
/// recorded or while retiring, extends a partial trace that starts at `start` when pushed after it.
pub(crate) proof fn kill_trace_from_direct_refund(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, post_u: KernelU, krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctx: KillCall,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, scope: KillScope, size: PageSize,
)
    requires
        lctx.cpu_id() == cpu_id, container_process_wf(krnl.ctn_mp, krnl.prc_mp),
        scope is Subtree,
        stage == (KillStage::Reclaim { flushed: true }) || stage is Retire,
        0 <= start <= before.len(),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*krnl), new_u: post_u }),
        kernel_u_process_quota_increased(kernel_k_to_kernel_u(*krnl), post_u, prc_ptr, size),
        post_u.ctn_mp == kernel_k_to_kernel_u(*krnl).ctn_mp,
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).being_killed(),
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn,
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, stage),
    ensures
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx) ==> {
            &&& kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx)
            &&& kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id)
            &&& kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id)
            &&& kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
            &&& kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
        },
{
    kill_step_pre_from_k(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, target, stage, scope); kill_refund_pre_from_k(krnl, target, krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn);
    kill_direct_refund_step_from_u(kernel_k_to_kernel_u(*krnl), post_u, cpu_id, prc_ptr, size);
    if kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx) { kill_trace_push(steps, before, start, pre, kernel_k_to_kernel_u(*krnl), post_u, cpu_id, ctx); }
}

/// Returning the target's whole `size` quota to the killer's process or its container and recording the return is a middle step.
pub(crate) proof fn kill_quota_step_from_u(
    pre: KernelU, returned: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, size: PageSize, scope: KillScope,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_reclaim_step_pre(pre, cpu_id, stage),
        pre.prc_mp[target].it is Some ==> pre.prc_mp[target].it->Some_0.lock_state is WriteLocked,
        kill_process_quota_stage_after(stage) == Some(KillStage::Quota { returned: size }),
        pre.ctn_mp.dom().contains(pre.prc_mp[target].owning_ctn),
        pre.prc_mp[target].pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty(),
        pre.prc_mp[target].it is Some ==> iommu_table_4k_empty(pre.prc_mp[target].it->Some_0),
        ({
            let process = pre.prc_mp[target];
            let killer_prc_ptr = pre.cpu_arr[cpu_id as int].current_prc->Some_0;
            let killer_process = pre.prc_mp[killer_prc_ptr];
            let to_killer_process = scope is Subtree && process.owning_ctn == killer_process.owning_ctn;
            let container = pre.ctn_mp[process.owning_ctn];
            returned == (KernelU {
                ctn_mp: if to_killer_process { pre.ctn_mp } else { pre.ctn_mp.insert(process.owning_ctn, match size {
                    PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k) as usize, ..container },
                    PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m) as usize, ..container },
                    PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g) as usize, ..container },
                }) },
                prc_mp: (if to_killer_process { pre.prc_mp.insert(killer_prc_ptr, match size {
                    PageSize::SZ4k => ProcessU { quota_4k: (killer_process.quota_4k + process.quota_4k) as usize, ..killer_process },
                    PageSize::SZ2m => ProcessU { quota_2m: (killer_process.quota_2m + process.quota_2m) as usize, ..killer_process },
                    PageSize::SZ1g => ProcessU { quota_1g: (killer_process.quota_1g + process.quota_1g) as usize, ..killer_process },
                }) } else { pre.prc_mp }).insert(target, match size {
                    PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
                    PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
                    PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
                }),
                ..pre
            })
        }),
        post == (KernelU {
            thrd_mp: returned.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Quota { returned: size }), ..returned.thrd_mp[thrd_ptr] }),
            ..returned
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_return_quota_step); }

/// Unlocking the target's reclaimed page table and IOMMU table once every quota size is returned is a middle step.
pub(crate) proof fn kill_unlock_table_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, scope: KillScope)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_reclaim_step_pre(pre, cpu_id, KillStage::Quota { returned: PageSize::SZ1g }),
        pre.prc_mp[target].it is Some ==> pre.prc_mp[target].it->Some_0.lock_state is WriteLocked,
        pre.prc_mp[target].pt->Some_0.mapping_4k == Map::<VAddr, MapEntry>::empty(),
        pre.prc_mp[target].pt->Some_0.mapping_2m == Map::<VAddr, MapEntry>::empty(),
        pre.prc_mp[target].pt->Some_0.mapping_1g == Map::<VAddr, MapEntry>::empty(),
        pre.prc_mp[target].pt->Some_0.pt_window_locks == Map::<WindowVa, LockStateU>::empty(),
        pre.prc_mp[target].pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty(),
        pre.prc_mp[target].it is Some ==> iommu_table_4k_empty(pre.prc_mp[target].it->Some_0),
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::TablesEmptied), ..pre.thrd_mp[thrd_ptr] }),
            prc_mp: pre.prc_mp.insert(target, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..pre.prc_mp[target].pt->Some_0 }),
                it: match pre.prc_mp[target].it { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None },
                ..pre.prc_mp[target]
            }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_unlock_table_step); }

/// Making the reclaimed target a zombie that releases its PCID to its container, and starting to retire it, is a middle
/// step.
pub(crate) proof fn kill_zombify_step_from_u(pre: KernelU, zombified: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, scope: KillScope)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is TablesEmptied,
        !pre.prc_mp[target].zombie,
        pre.ctn_mp.dom().contains(pre.prc_mp[target].owning_ctn),
        ({
            let process = pre.prc_mp[target];
            let container = pre.ctn_mp[process.owning_ctn];
            zombified == (KernelU {
                ctn_mp: pre.ctn_mp.insert(process.owning_ctn, ContainerU { free_pcids: if process_sole_live_pcid_holder(pre, target) { container.free_pcids.push(process.pcid) } else { container.free_pcids }, ..container }),
                prc_mp: pre.prc_mp.insert(target, ProcessU { zombie: true, pt: None, it: None, ..process }),
                ..pre
            })
        }),
        post == (KernelU {
            thrd_mp: zombified.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Retire), ..zombified.thrd_mp[thrd_ptr] }),
            ..zombified
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_zombify_step); }

/// An empty zombie target going straight to retiring is a middle step.
pub(crate) proof fn kill_zombie_retire_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, scope: KillScope)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Walk,
        pre.prc_mp[target].children.len() == 0,
        pre.prc_mp[target].owned_thrds.len() == 0,
        pre.prc_mp[target].zombie,
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, target, KillStage::Retire), ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
    ensures kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_process_start_retire_zombie_step); }

/// The one step pushed since `before` is the partial trace after entering, which counts no table-phase or retire step.
pub(crate) proof fn kill_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        kill_process_enter_step_pre(pre, cpu_id, child_idx),
        kill_process_enter_step(pre, post, cpu_id, child_idx),
    ensures
        kill_partial_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, KillCall::Process { child_idx }),
        kill_process_table_count(steps.view().subrange(before.len() as int, steps.view().len() as int), cpu_id) == 0,
        kill_process_retire_count(steps.view().subrange(before.len() as int, steps.view().len() as int), cpu_id) == 0,
{ reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_process_table_count); reveal(kill_process_retire_count); }

/// Retiring the empty zombie target, which raises its container's 4K quota to `quota`, and walking its parent again is a
/// middle step.
pub(crate) proof fn kill_retire_step_from_u(
    pre: KernelU, retired: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, killer_quota: usize, container_quota: usize, scope: KillScope,
)
    requires
        kill_process_middle_step_pre(pre, cpu_id),
        (scope is Subtree) == (pre.prc_mp[target].owning_ctn == pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn),
        pre.prc_mp.dom().contains(pre.cpu_arr[cpu_id as int].current_prc->Some_0),
        pre.cpu_arr[cpu_id as int].current_prc->Some_0 != target,
        kill_killer(pre, cpu_id) == thrd_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, kill_process_stage(pre, cpu_id)),
        kill_process_target(pre, cpu_id) == target,
        kill_process_stage(pre, cpu_id) is Retire,
        pre.prc_mp[target].children.len() == 0,
        pre.prc_mp[target].owned_thrds.len() == 0,
        pre.prc_mp[target].zombie,
        pre.prc_mp[target].parent == Some(parent_ptr),
        pre.ctn_mp.dom().contains(pre.prc_mp[target].owning_ctn),
        scope is Subtree ==> container_quota == pre.ctn_mp[pre.prc_mp[target].owning_ctn].quota_4k,
        (if pre.prc_mp[target].owning_ctn == pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn {
            pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].quota_4k
        } else { pre.ctn_mp[pre.prc_mp[target].owning_ctn].quota_4k }) < (if scope is Subtree { killer_quota } else { container_quota }),
        ({
            let process = pre.prc_mp[target];
            let killer_prc_ptr = pre.cpu_arr[cpu_id as int].current_prc->Some_0;
            let to_killer_process = process.owning_ctn == pre.prc_mp[killer_prc_ptr].owning_ctn;
            let container = pre.ctn_mp[process.owning_ctn];
            retired == (KernelU {
                ctn_mp: pre.ctn_mp.insert(process.owning_ctn, ContainerU { owned_prcs: container.owned_prcs.remove(target), quota_4k: container_quota, ..container }),
                prc_mp: Map::new(pre.prc_mp.dom().remove(target), |p: RwLockProcessPtr| {
                    let q = if p == killer_prc_ptr && pre.prc_mp[killer_prc_ptr].owning_ctn == process.owning_ctn { ProcessU { quota_4k: killer_quota, ..pre.prc_mp[p] } } else { pre.prc_mp[p] };
                    if process.uppertree_seq.contains(p) {
                        ProcessU { children: if p == parent_ptr { q.children.remove_value(target) } else { q.children }, subtree_set: q.subtree_set.remove(target), ..q }
                    } else { q }
                }),
                ..pre
            })
        }),
        post == (KernelU {
            thrd_mp: retired.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: kill_scope_progress(scope, parent_ptr, KillStage::Walk), ..retired.thrd_mp[thrd_ptr] }),
            ..retired
        }),
    ensures
        kill_process_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_process_retire_step(pre, post, cpu_id),
{
    reveal(kill_process_retire_step);
    let process = pre.prc_mp[target];
    let killer_prc_ptr = pre.cpu_arr[cpu_id as int].current_prc->Some_0;
    let to_killer_process = pre.thrd_mp[kill_killer(pre, cpu_id)].syscall_progress->Some_0 is KillProcess && process.owning_ctn == pre.prc_mp[killer_prc_ptr].owning_ctn;
    let quota_4k = if to_killer_process { post.prc_mp[killer_prc_ptr].quota_4k } else { post.ctn_mp[process.owning_ctn].quota_4k };
    assert_maps_equal!(post.prc_mp, Map::new(pre.prc_mp.dom().remove(target), |p: RwLockProcessPtr| {
        let q = if to_killer_process && p == killer_prc_ptr { ProcessU { quota_4k, ..pre.prc_mp[p] } } else { pre.prc_mp[p] };
        if process.uppertree_seq.contains(p) {
            ProcessU { children: if p == parent_ptr { q.children.remove_value(target) } else { q.children }, subtree_set: q.subtree_set.remove(target), ..q }
        } else { q }
    }));
}

/// From `before` to `after`, counted after `start`: no step at the container kill's own stages, no free page move and no table-phase
/// step is added, at most `added` other steps are added, and the retire, thread and killed-thread reclaim counts do not fall.
#[verifier::opaque]
pub open spec fn kill_steps_added_outside_tables(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId, added: nat) -> bool {
    let b = before.subrange(start, before.len() as int);
    let a = after.subrange(start, after.len() as int);
    &&& kill_container_own_count(a, cpu_id) == kill_container_own_count(b, cpu_id)
    &&& kill_container_page_move_count(a, cpu_id) == kill_container_page_move_count(b, cpu_id)
    &&& kill_process_table_count(a, cpu_id) == kill_process_table_count(b, cpu_id)
    &&& kill_container_table_count(a, cpu_id) == kill_container_table_count(b, cpu_id)
    &&& kill_process_retire_count(b, cpu_id) <= kill_process_retire_count(a, cpu_id)
    &&& kill_container_other_count(a, cpu_id) <= kill_container_other_count(b, cpu_id) + added
    &&& kill_container_thread_count(b, cpu_id) <= kill_container_thread_count(a, cpu_id)
    &&& kill_container_reclaim_count(b, cpu_id) <= kill_container_reclaim_count(a, cpu_id)
}

/// No step added: `kill_steps_added_outside_tables` with nothing added.
pub(crate) proof fn kill_steps_added_outside_tables_refl(steps: Seq<KernelStep>, start: int, cpu_id: CpuId)
    ensures kill_steps_added_outside_tables(steps, steps, start, cpu_id, 0),
{ reveal(kill_steps_added_outside_tables); }

/// Two extensions in a row add at most their sum.
pub(crate) proof fn kill_steps_added_outside_tables_trans(a: Seq<KernelStep>, b: Seq<KernelStep>, c: Seq<KernelStep>, start: int, cpu_id: CpuId, k1: nat, k2: nat, k: nat)
    requires kill_steps_added_outside_tables(a, b, start, cpu_id, k1), kill_steps_added_outside_tables(b, c, start, cpu_id, k2), k1 + k2 <= k,
    ensures kill_steps_added_outside_tables(a, c, start, cpu_id, k),
{ reveal(kill_steps_added_outside_tables); }

/// A middle step pushed after the partial trace that starts at `start` extends it. It adds at most one table-phase step and
/// none when it starts walking or working on a thread, and adds one retire step when it retires the target.
pub(crate) proof fn kill_trace_push(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, step_pre: KernelU, step_post: KernelU, cpu_id: CpuId, ctx: KillCall)
    requires
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        steps.view() == before.push(KernelStep { old_u: step_pre, new_u: step_post }),
        kill_process_middle_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id),
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
        kill_process_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= kill_process_table_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_process_stage(step_pre, cpu_id) is Walk || kill_process_stage(step_pre, cpu_id) is Thread
            ==> kill_process_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_process_table_count(before.subrange(start, before.len() as int), cpu_id),
        kill_process_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_process_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_process_retire_step(step_pre, step_post, cpu_id)
            ==> kill_process_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_process_retire_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_process_stage(step_pre, cpu_id) is Walk || kill_process_stage(step_pre, cpu_id) is Thread
            ==> kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_stage(step_pre, cpu_id) is Process && kill_process_retire_step(step_pre, step_post, cpu_id)
            ==> kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_retire_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= kill_container_other_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_container_stage(step_pre, cpu_id) is Process && kill_process_table_phase_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id)
            ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_thread_taken_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id)
            ==> kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_process_stage(step_pre, cpu_id) is Walk ==> kill_steps_added_outside_tables(before, steps.view(), start, cpu_id, 1),
{
    reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_container_partial_trace); reveal(kill_process_middle_step_pre); reveal(kill_steps_added_outside_tables);
    let step = KernelStep { old_u: step_pre, new_u: step_post };
    assert(steps.view().subrange(start, steps.view().len() as int) =~= before.subrange(start, before.len() as int).push(step));
    trace_push_implies_kill_process_table_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_process_retire_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_table_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_retire_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_own_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_page_move_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_other_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_thread_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    trace_push_implies_kill_container_reclaim_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
}

/// Steps reclaiming killed threads of `victim_container`, the target's container, recorded after the partial trace that
/// starts at `start` while the killer's cpu, the killer, the lock modes, kill marks, and owning containers of its held
/// processes, and the lock mode and upper tree of the victim container of `scope` keep their projection at `entry`,
/// extend it. They add no retire step, and no table-phase step while the kill walks or works on a thread.
pub(crate) proof fn kill_trace_from_killed_thread_reclaim(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, entry: KernelU, cpu_id: CpuId, ctx: KillCall, prc_ptr: RwLockProcessPtr,
    target: RwLockProcessPtr, victim_container: RwLockContainerPtr, stage: KillStage, scope: KillScope, processes: Set<RwLockProcessPtr>,
    containers: Set<RwLockContainerPtr>,
)
    requires
        entry.prc_mp[prc_ptr].owning_ctn == entry.thrd_mp[kill_killer(entry, cpu_id)].owning_ctn,
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        kernel_steps_prefix_unchanged(before, steps.view()),
        kill_process_middle_step_pre(entry, cpu_id),
        entry.thrd_mp[kill_killer(entry, cpu_id)].syscall_progress == kill_scope_progress(scope, target, stage),
        entry.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kill_process_target(entry, cpu_id) == target,
        scope is Subtree ==> entry.prc_mp[target].owning_ctn == entry.cpu_arr[cpu_id as int].owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> entry.prc_mp[target].owning_ctn == container && entry.ctn_mp[container].uppertree_seq.contains(entry.cpu_arr[cpu_id as int].owning_ctn),
        entry.prc_mp[target].owning_ctn == victim_container,
        killed_thread_reclaim_partial_trace(steps.view(), before.len() as int, entry, cpu_id, processes, containers, victim_container),
        processes.contains(prc_ptr),
        processes.contains(target),
        scope matches KillScope::Container { ctn_ptr: container } ==> containers.contains(container),
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
        stage is Walk || stage is Thread ==> kill_process_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_process_table_count(before.subrange(start, before.len() as int), cpu_id),
        stage is Walk || stage is Thread ==> kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(before.subrange(start, before.len() as int), cpu_id),
        kill_process_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_process_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) + kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id)
            <= kill_container_other_count(before.subrange(start, before.len() as int), cpu_id) + kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
{
    reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_container_partial_trace); reveal(kill_process_middle_step_pre); reveal(kernel_steps_prefix_unchanged);
    reveal(killed_thread_reclaim_partial_trace); reveal(kernel_u_killed_thread_reclaim_within_container);
    steps_extended_outside_own_stage_implies_kill_container_own_count_unchanged(before, steps.view(), start, cpu_id);
    steps_extended_outside_own_stage_implies_kill_container_page_move_count_unchanged(before, steps.view(), start, cpu_id);
    steps_extended_implies_kill_container_other_count_le_len_added(before, steps.view(), start, cpu_id);
    reclaim_steps_extended_implies_kill_container_reclaim_count_added(before, steps.view(), start, cpu_id);
    steps_extended_implies_kill_container_thread_count_monotone(before, steps.view(), start, cpu_id);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int), before.subrange(start, before.len() as int) + steps.view().subrange(before.len() as int, steps.view().len() as int));
    steps_extended_implies_kill_process_retire_count_monotone(before, steps.view(), start, cpu_id);
    if stage is Walk || stage is Thread {
        steps_extended_outside_table_phase_implies_kill_process_table_count_unchanged(before, steps.view(), start, cpu_id);
        steps_extended_outside_table_phase_implies_kill_container_table_count_unchanged(before, steps.view(), start, cpu_id);
    }
}

/// A section that flushes cpu `c`'s TLB for `pcid` and changes only cpu state, TLBs, needflush flags, and page-table ghost
/// state that keeps every table's lock mode, mappings, and window locks changes only the TLB projection, and, if it changes
/// it, clears what `c` caches under `pcid` down to what it may cache in the state with `pre`'s page tables, on a cpu `c` that
/// is inside a kernel step or runs `prc`, or marks `c` for a flush so that it shows nothing under `pcid`.
pub(crate) proof fn kill_tlb_flush_step_from_k(pre: &KernelK, post: &KernelK, c: CpuId, pcid: Pcid, flushed: bool, prc: RwLockProcessPtr)
    requires
        post.inv(),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, pt_mp: post.pt_mp, pt_lower: post.pt_lower, cpu_op: post.cpu_op, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &KernelK { pcid_needflush: pre.pcid_needflush, ..*post }),
        forall|cpu: CpuId| #![trigger post.cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==> post.cpu_arr.spec_index(cpu).value.locking_thread() == pre.cpu_arr.spec_index(cpu).value.locking_thread(),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(pt)] pre.pt_mp.dom().contains(pt) ==> {
            &&& post.pt_mp.spec_index(pt).locking_thread() == pre.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g()
            &&& post.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks
        },
        index_valid(NUM_CPUS, c),
        post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((c, pcid), post.cpu_tlb.spec_index((c, pcid))) } else { pre.cpu_tlb.view() },
        (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*post }).inv(),
        flushed ==> cpu_tlb_subset_of_cacheable(KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*post }, c, pcid, post.cpu_tlb.spec_index((c, pcid)), post.cpu_tlb.structure_cache((c, pcid))),
        flushed ==> pre.cpu_op.view().view()[c as int] is InStep || pre.cpu_arr.spec_index(c).value.view().view().current_prc == Some(prc),
        pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, c, pcid),
        pcid_valid(pcid) ==> post.pcid_needflush.spec_index(c, pcid).view().needflush == !flushed,
    ensures
        kernel_k_to_kernel_u(*post) == (KernelU { cpu_tlb: cpu_tlb_to_u(*post), ..kernel_k_to_kernel_u(*pre) }),
        (kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post)) == (cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post)),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) ==> kernel_u_cpu_tlb_pcid_flushed(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), pcid, None),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) ==> kill_process_tlb_flushed_cpus_in_step_or_running(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), prc),
{
    reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    kernel_cpu_tlb_pcid_flushed_implies_u_step(pre, post, c, pcid, flushed); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    if kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) {
        let cpu = pre.cpu_arr.spec_index(c).value.view().view();
        reveal(kill_process_tlb_flushed_cpus_in_step_or_running); kernel_cpu_projection_at(pre, c);
        process_cpu_wf_at(post.prc_mp, post.cpu_arr, c);
        if cpu.current_prc is Some {
            kernel_process_projection_at(pre, cpu.current_prc->Some_0);
            process_pcid_counter_wf_process_at(post.ctn_mp, post.prc_mp, post.pcid_counters_mp, cpu.current_prc->Some_0); process_objects_wf_at(post.prc_mp, cpu.current_prc->Some_0);
        }
    }
}

/// A flush step of the target's PCID `pcid`, recorded after the partial trace that starts at `start` once every user 4K
/// leaf of the target is cleared, extends it by at most one step.
pub(crate) proof fn kill_trace_push_tlb_flush(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, step_pre: KernelU, step_post: KernelU, cpu_id: CpuId, ctx: KillCall, pcid: Pcid,
)
    requires
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        steps.view() == record_u_change(before, step_pre, step_post),
        step_pre != step_post ==> kernel_u_cpu_tlb_pcid_flushed(step_pre, step_post, pcid, None),
        step_pre != step_post ==> kill_process_tlb_flushed_cpus_in_step_or_running(step_pre, step_post, kill_process_target(step_pre, cpu_id)),
        kill_process_middle_step_pre(step_pre, cpu_id),
        kill_process_flush_step_pre(step_pre, cpu_id),
        step_pre.prc_mp[kill_process_target(step_pre, cpu_id)].pcid == pcid,
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
        before.len() <= steps.view().len() <= before.len() + 1,
        kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_stage(step_pre, cpu_id) is Process ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
{
    reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_container_partial_trace); reveal(kill_target_process_tlb_flush_step);
    if step_pre == step_post { assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int), before.subrange(start, before.len() as int)); }
    else {
        let step = KernelStep { old_u: step_pre, new_u: step_post };
        assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int), before.subrange(start, before.len() as int).push(step));
        reveal(kill_process_middle_step_pre);
        trace_push_implies_kill_container_own_count_step_added(before.subrange(start, before.len() as int), step, cpu_id); trace_push_implies_kill_container_other_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
        trace_push_implies_kill_container_page_move_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
        trace_push_implies_kill_container_thread_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
        trace_push_implies_kill_container_reclaim_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    }
}

/// The steps recorded after the partial trace `before`, which starts at `start`, each hiding the user L4 entry
/// `hidden[k].0` of the target's page table `pagetable` from `hidden[k].1` to `hidden[k].2`, extend it. The killer on
/// `cpu_id` reclaims the target before the flush in `scope` and write-holds its tables; every hide starts from a state whose
/// typed lock maps align with `lctx` and that keeps the objects it holds at `entry`.
pub(crate) proof fn hidden_root_steps_implies_kill_trace(
    steps: Seq<KernelStep>, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, ctx: KillCall, entry: KernelK, lctx: LocalContext, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, scope: KillScope, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>,
    hidden: Seq<(L4Index, KernelK, KernelK)>, count: int,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        0 <= count <= hidden.len(),
        steps.len() == before.len() + hidden.len(),
        forall|j: int| #![trigger steps[j]] 0 <= j < before.len() ==> steps[j] == before[j],
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        entry.prc_mp.dom().contains(target),
        entry.prc_mp.spec_index(target).being_killed(),
        !entry.prc_mp.spec_index(target).view().zombie,
        entry.prc_mp.spec_index(target).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(target).view().it_ptr == iommu_table,
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, KillStage::Reclaim { flushed: false }),
        scope matches KillScope::Container { ctn_ptr: container } ==> entry.ctn_mp.dom().contains(container) && typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write),
        scope is Subtree ==> entry.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> entry.prc_mp.spec_index(target).view_rodata().view().owning_ctn == container
            && entry.ctn_mp.spec_index(container).view().uppertree_seq.view().contains(entry.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        forall|k: int| #![trigger hidden[k]] 0 <= k < hidden.len() ==> {
            &&& steps[before.len() + k] == (KernelStep { old_u: kernel_k_to_kernel_u(hidden[k].1), new_u: kernel_k_to_kernel_u(hidden[k].2) })
            &&& process_pagetable_wf(hidden[k].1.prc_mp, hidden[k].1.pt_mp)
            &&& hide_user_l4_entry_eof_transition_framing(hidden[k].1, hidden[k].2, pagetable, hidden[k].0)
            &&& hidden[k].1.pt_mp.dom().contains(pagetable)
            &&& hidden[k].1.inv()
            &&& forall|i4: L4Index| #![trigger whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).spec_resolve_mapping_l4(i4)]
                whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).kernel_l4_end() <= i4 && i4 < hidden[k].0
                    ==> whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).spec_resolve_mapping_l4(i4) is None
            &&& typed_lock_maps_aligned(&hidden[k].1, &lctx)
            &&& held_cpus_unchanged(entry.cpu_arr, hidden[k].1.cpu_arr, &lctx) && held_containers_unchanged(entry.ctn_mp, hidden[k].1.ctn_mp, &lctx)
            &&& held_processes_unchanged(entry.prc_mp, hidden[k].1.prc_mp, &lctx) && held_threads_unchanged(entry.thrd_mp, hidden[k].1.thrd_mp, &lctx)
        },
    ensures
        kill_partial_trace(steps.subrange(start, before.len() + count), pre, cpu_id, ctx),
        kill_container_own_count(steps.subrange(start, before.len() + count), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.subrange(start, before.len() + count), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(steps.subrange(start, before.len() + count), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.subrange(start, before.len() + count), cpu_id),
        kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.subrange(start, before.len() + count), cpu_id),
    decreases count,
{
    if count == 0 { assert_seqs_equal!(steps.subrange(start, before.len() as int), before.subrange(start, before.len() as int)); }
    else {
        hidden_root_steps_implies_kill_trace(steps, before, start, pre, cpu_id, ctx, entry, lctx, prc_ptr, thrd_ptr, target, scope, pagetable, iommu_table, hidden, count - 1);
        let h = hidden[count - 1];
        let shorter = steps.subrange(start, before.len() + count - 1);
        assert_seqs_equal!(steps.subrange(start, before.len() + count), shorter.push(steps[before.len() + count - 1]));
        kill_step_pre_from_k(&h.1, &lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: false }, scope);
        kill_reclaim_pre_from_k(&h.1, &lctx, cpu_id, thrd_ptr, target, KillStage::Reclaim { flushed: false }, pagetable, iommu_table);
        process_pagetable_wf_process_at(h.1.prc_mp, h.1.pt_mp, target);
        hide_user_l4_entries_hide_step_from_k(&h.1, &h.2, pagetable, h.0);
        pagetable_user_roots_below_unresolved_implies_u_pagetable_keys_at_or_above(&h.1, pagetable, h.0);
        kill_table_hidden_step_from_u(kernel_k_to_kernel_u(h.1), kernel_k_to_kernel_u(h.2), cpu_id, target, h.0);
        reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_container_partial_trace); reveal(kill_process_middle_step_pre);
        trace_push_implies_kill_container_own_count_step_added(shorter, steps[before.len() + count - 1], cpu_id);
        trace_push_implies_kill_container_page_move_count_step_added(shorter, steps[before.len() + count - 1], cpu_id);
        trace_push_implies_kill_container_other_count_step_added(shorter, steps[before.len() + count - 1], cpu_id);
        trace_push_implies_kill_container_thread_count_step_added(shorter, steps[before.len() + count - 1], cpu_id);
        trace_push_implies_kill_container_reclaim_count_step_added(shorter, steps[before.len() + count - 1], cpu_id);
    }
}

/// Refund steps, recorded after the partial trace that starts at `start` while the killer's cpu and the lock modes and
/// kill marks of the killer's process and the target keep their projection at `entry` and the killer keeps its lock
/// mode and its progress at `stage`, after the flush is recorded or while retiring, in `scope`, each growing the 4K, 2M, or 1G
/// quota of the target's container `ctn_ptr`, the container of the killer's cpu, extend it. The entry user state is projected
/// here from the caller's complete K snapshot.
pub(crate) proof fn kill_trace_from_refund(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, entry_k: KernelK, cpu_id: CpuId, ctx: KillCall, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, ctn_ptr: RwLockContainerPtr, scope: KillScope,
)
    requires
        stage == (KillStage::Reclaim { flushed: true }) || stage is Retire,
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        kill_process_middle_step_pre(kernel_k_to_kernel_u(entry_k), cpu_id),
        kernel_k_to_kernel_u(entry_k).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(entry_k).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(entry_k).prc_mp[target].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(entry_k).prc_mp[prc_ptr].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(entry_k).cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        kill_process_target(kernel_k_to_kernel_u(entry_k), cpu_id) == target,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            &&& scope is Subtree ==> steps.view()[j].new_u.ctn_mp[ctn_ptr] == old_u.ctn_mp[ctn_ptr]
            &&& kernel_u_container_quota_4k_increased(old_u, steps.view()[j].new_u, ctn_ptr) || kernel_u_container_quota_2m_increased(old_u, steps.view()[j].new_u, ctn_ptr)
                || kernel_u_container_quota_1g_increased(old_u, steps.view()[j].new_u, ctn_ptr)
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
            &&& old_u.cpu_arr[cpu_id as int] == kernel_k_to_kernel_u(entry_k).cpu_arr[cpu_id as int]
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[thrd_ptr].syscall_progress == kill_scope_progress(scope, target, stage)
            &&& scope matches KillScope::Container { ctn_ptr: container } ==> old_u.ctn_mp.dom().contains(container) && old_u.ctn_mp[container].lock_state is WriteLocked
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].lock_state == kernel_k_to_kernel_u(entry_k).prc_mp[prc_ptr].lock_state
            &&& old_u.prc_mp[prc_ptr].owning_ctn == kernel_k_to_kernel_u(entry_k).prc_mp[prc_ptr].owning_ctn
            &&& old_u.prc_mp.dom().contains(target)
            &&& old_u.prc_mp[target].lock_state == kernel_k_to_kernel_u(entry_k).prc_mp[target].lock_state
            &&& old_u.prc_mp[target].being_killed == kernel_k_to_kernel_u(entry_k).prc_mp[target].being_killed
            &&& old_u.prc_mp[target].owning_ctn == kernel_k_to_kernel_u(entry_k).prc_mp[target].owning_ctn
        },
    ensures
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx) ==> {
            &&& kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx)
            &&& kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id)
            &&& kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id)
            &&& scope is Container ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id)
            &&& kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
            &&& kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
        },
{
    if kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx) {
        reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_container_partial_trace); reveal(kill_process_middle_step_pre);
        assert forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len()
            implies kill_process_refund_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id) by { kill_refund_step_from_u(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id); };
        assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int), before.subrange(start, before.len() as int) + steps.view().subrange(before.len() as int, steps.view().len() as int));
        assert(kernel_steps_prefix_unchanged(before, steps.view())) by { reveal(kernel_steps_prefix_unchanged); assert_seqs_equal!(steps.view().subrange(0, before.len() as int), before); };
        steps_extended_outside_own_stage_implies_kill_container_own_count_unchanged(before, steps.view(), start, cpu_id);
        steps_extended_outside_own_stage_implies_kill_container_page_move_count_unchanged(before, steps.view(), start, cpu_id);
        if scope is Container { steps_extended_in_table_phase_implies_kill_container_other_count_unchanged(before, steps.view(), start, cpu_id); }
        steps_extended_implies_kill_container_thread_count_monotone(before, steps.view(), start, cpu_id);
        steps_extended_implies_kill_container_reclaim_count_monotone(before, steps.view(), start, cpu_id);
    }
}

/// One step pushed after the partial trace that starts at `start`, from the projection of `krnl` while the kill holds its
/// cpu, process, thread, and target at `stage`, after the flush is recorded or while retiring, in `scope`, that grows the 4K, 2M,
/// or 1G quota of the target's container or of one of its ancestors, extends it.
pub(crate) proof fn kill_trace_from_scoped_credit(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, post_u: KernelU, krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctx: KillCall,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, stage: KillStage, scope: KillScope,
)
    requires
        lctx.cpu_id() == cpu_id, container_process_wf(krnl.ctn_mp, krnl.prc_mp),
        scope is Container,
        stage == (KillStage::Reclaim { flushed: true }) || stage is Retire,
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, ctx),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*krnl), new_u: post_u }),
        kernel_u_container_quota_4k_increased(kernel_k_to_kernel_u(*krnl), post_u, krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn)
            || kernel_u_container_quota_2m_increased(kernel_k_to_kernel_u(*krnl), post_u, krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn)
            || kernel_u_container_quota_1g_increased(kernel_k_to_kernel_u(*krnl), post_u, krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).being_killed(),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, stage),
        scope matches KillScope::Container { ctn_ptr: container } ==> krnl.ctn_mp.dom().contains(container) && typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write),
        scope is Subtree ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == container
            && krnl.ctn_mp.spec_index(container).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
    ensures
        kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(before.subrange(start, before.len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(before.subrange(start, before.len() as int), cpu_id),
        kill_container_thread_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
        kill_container_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
{
    kill_step_pre_from_k(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, target, stage, scope); kill_refund_pre_from_k(krnl, target, krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn);
    kill_refund_step_from_u(kernel_k_to_kernel_u(*krnl), post_u, cpu_id); kill_trace_push(steps, before, start, pre, kernel_k_to_kernel_u(*krnl), post_u, cpu_id, ctx);
}

/// Growing the 4K, 2M, or 1G quota of the target's container or of one of its ancestors, and nothing else, after the flush is
/// recorded or while retiring, is a refund step.
pub(crate) proof fn kill_refund_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        pre.thrd_mp[kill_killer(pre, cpu_id)].syscall_progress->Some_0 is KillProcess
            ==> post.ctn_mp[pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn]
                == pre.ctn_mp[pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn],
        kill_process_stage(pre, cpu_id) == (KillStage::Reclaim { flushed: true }) || kill_process_stage(pre, cpu_id) is Retire,
        kernel_u_container_quota_4k_increased(pre, post, pre.prc_mp[kill_process_target(pre, cpu_id)].owning_ctn)
            || kernel_u_container_quota_2m_increased(pre, post, pre.prc_mp[kill_process_target(pre, cpu_id)].owning_ctn)
            || kernel_u_container_quota_1g_increased(pre, post, pre.prc_mp[kill_process_target(pre, cpu_id)].owning_ctn),
    ensures kill_process_refund_step(pre, post, cpu_id),
{ reveal(kill_process_refund_step); }

/// The exit step pushed after the partial trace that starts at `start`, in which each retired target accounts for at most
/// `process_tables_step_bound()` table-phase steps, completes the trace of a kill.
pub(crate) proof fn kill_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize)
    requires
        0 <= start <= before.len(),
        kill_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id, KillCall::Process { child_idx }),
        kill_process_table_count(before.subrange(start, before.len() as int), cpu_id) <= process_tables_step_bound() * kill_process_retire_count(before.subrange(start, before.len() as int), cpu_id),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: post }),
        kill_process_exit_step_pre(finish_pre, cpu_id),
        kill_process_exit_step(finish_pre, post, cpu_id),
    ensures kill_process_syscall_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, child_idx, true),
{
    reveal(kill_partial_trace); reveal(kill_process_partial_trace); reveal(kill_process_syscall_trace);
    assert(steps.view().subrange(start, steps.view().len() as int).drop_last() =~= before.subrange(start, before.len() as int));
}

/// A rejected call records no step.
pub(crate) proof fn kill_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, child_idx: usize)
    requires trace.len() == 0,
    ensures kill_process_syscall_trace(trace, pre, pre, cpu_id, child_idx, false),
{ reveal(kill_process_syscall_trace); }

/// A step pushed onto a nonempty trace adds one table-phase step exactly when it starts in the table phase.
pub(crate) proof fn trace_push_implies_kill_process_table_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_process_table_count(trace.push(step), cpu_id) == kill_process_table_count(trace, cpu_id) + if kill_process_table_phase_step(step, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_process_table_count); assert(trace.push(step).drop_last() =~= trace); }

/// A step pushed onto a nonempty trace adds one retire step exactly when it retires a target.
pub(crate) proof fn trace_push_implies_kill_process_retire_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures kill_process_retire_count(trace.push(step), cpu_id) == kill_process_retire_count(trace, cpu_id) + if kill_process_retire_step(step.old_u, step.new_u, cpu_id) { 1nat } else { 0nat },
{ reveal(kill_process_retire_count); assert(trace.push(step).drop_last() =~= trace); }

/// Extending `before` to `after` adds at most as many table-phase steps after `start` as it adds steps.
pub(crate) proof fn steps_extended_implies_kill_process_table_count_le_len_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures
        before.len() <= after.len(),
        kill_process_table_count(after.subrange(start, after.len() as int), cpu_id) <= kill_process_table_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert(after.subrange(start, after.len() as int) =~= before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_process_table_count_le_len_added(before, shorter, start, cpu_id);
        reveal(kill_process_table_count);
        assert(after.subrange(start, after.len() as int).drop_last() =~= shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` with steps that all start outside the table phase keeps the table-phase count after `start`.
pub(crate) proof fn steps_extended_outside_table_phase_implies_kill_process_table_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> !kill_process_table_phase_step(after[j], cpu_id),
    ensures kill_process_table_count(after.subrange(start, after.len() as int), cpu_id) == kill_process_table_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert(after.subrange(start, after.len() as int) =~= before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        assert(shorter.subrange(0, before.len() as int) =~= before);
        steps_extended_outside_table_phase_implies_kill_process_table_count_unchanged(before, shorter, start, cpu_id);
        reveal(kill_process_table_count);
        assert(after.subrange(start, after.len() as int).drop_last() =~= shorter.subrange(start, shorter.len() as int));
        assert(after.subrange(start, after.len() as int).last() == after[after.len() - 1]);
    }
}

/// Extending `before` to `after` never lowers the retire count after `start`.
pub(crate) proof fn steps_extended_implies_kill_process_retire_count_monotone(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures kill_process_retire_count(before.subrange(start, before.len() as int), cpu_id) <= kill_process_retire_count(after.subrange(start, after.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    hide(kill_process_retire_step);
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert(after.subrange(start, after.len() as int) =~= before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_kill_process_retire_count_monotone(before, shorter, start, cpu_id);
        reveal(kill_process_retire_count);
        assert(after.subrange(start, after.len() as int).drop_last() =~= shorter.subrange(start, shorter.len() as int));
    }
}
} // verus!
