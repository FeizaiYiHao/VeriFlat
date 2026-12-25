use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal, assert_sets_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_thread_exit_spec::*;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::hide_user_l4_entries_eof::hide_user_l4_entry_eof_transition_framing;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries_eof::hide_user_l4_entry_eof_transition_framing;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::hide_user_l4_entries_trace::hide_user_l4_entries_hide_step_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries_trace::hide_user_l4_entries_hide_step_from_k;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::unmap_4k_spec::current_process_tlb_flush_step;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::unmap_4k_spec::current_process_tlb_flush_step;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn thread_exit_syscall_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let container = krnl.ctn_mp.spec_index(c.owning_ctn);
            let process = krnl.prc_mp.spec_index(c.current_prc->Some_0);
            let thread = krnl.thrd_mp.spec_index(c.current_thrd->Some_0);
            let live = c.state is Running && !cpu.being_killed();
            let root = process.view_rodata().view().depth == 0;
            let refused = if root { container.being_killed() } else { process.being_killed() };
            &&& live ==> krnl.ctn_mp.dom().contains(c.owning_ctn) && krnl.prc_mp.dom().contains(c.current_prc->Some_0) && krnl.thrd_mp.dom().contains(c.current_thrd->Some_0)
            &&& ret is CpuIdle ==> !live || !refused
            &&& ret is ErrorThreadKilled ==> live && refused && thread.being_killed()
            &&& ret is ErrorContainerKilled ==> live && root && container.being_killed() && !thread.being_killed()
            &&& ret is ErrorProcessKilled ==> live && !root && process.being_killed() && !thread.being_killed()
            &&& ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorContainerKilled || ret is ErrorProcessKilled
        },
    ensures
        thread_exit_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(krnl, c.owning_ctn); }
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
    if krnl.thrd_mp.dom().contains(c.current_thrd->Some_0) { kernel_thread_projection_at(krnl, c.current_thrd->Some_0); }
}

/// The entry state's K facts of a refused exit give the zombie step precondition for the running `thrd_ptr` of `prc_ptr` in `ctn_ptr`.
pub(super) proof fn thread_exit_zombify_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& cpu.locking_thread() is None
            &&& c.state is Running
            &&& !cpu.being_killed()
            &&& c.current_prc == Some(prc_ptr)
            &&& c.current_thrd == Some(thrd_ptr)
            &&& c.owning_ctn == ctn_ptr
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& thread.view().owning_ctn == ctn_ptr
            &&& if process.view_rodata().view().depth == 0 { krnl.ctn_mp.spec_index(ctn_ptr).being_killed() } else { process.being_killed() }
        },
    ensures
        thread_exit_zombify_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_container_projection_at(krnl, ctn_ptr); kernel_process_projection_at(krnl, prc_ptr);
    reveal(thread_exit_zombify_step_pre);
}

/// The running thread `thrd_ptr` becoming a zombie while `cpu_id` goes idle, flushing the default-PCID TLB entry when
/// `flushed_default_pcid`, is the zombie step on `pre`/`post`.
pub(super) proof fn thread_exit_zombify_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        post == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[cpu_id as int] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, fp: None, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            cpu_tlb: post.cpu_tlb,
            ..pre
        }),
        kernel_u_cpu_tlbs_noncurrent_dropped(post, if flushed_default_pcid {
            pre.cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { pre.cpu_tlb }, cpu_id, KERNEL_DEFAULT_PCID),
    ensures
        thread_exit_zombify_step(pre, post, cpu_id),
{ reveal(thread_exit_zombify_step); }

/// The zombie step recorded after `before` from `pre` is the complete trace of a refused call.
pub(super) proof fn thread_exit_trace_zombie_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, bound: nat)
    requires
        1 <= bound,
        pre != post,
        steps.view() == record_u_change(before, pre, post),
        thread_exit_zombify_step_pre(pre, cpu_id),
        thread_exit_zombify_step(pre, post, cpu_id),
    ensures
        thread_exit_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, bound),
{ reveal(thread_exit_zombify_step_pre); reveal(thread_exit_syscall_trace); }

/// The K facts of `krnl` give the enter step precondition for the running `thrd_ptr` of `prc_ptr` in `ctn_ptr`, whose caller `caller`
/// is a dangling thread exactly when `dangling`: the process, the thread, and its caller are unlocked and the cpu is unlocked or, for
/// the root process, write-locked by `cpu_id` in a step with the container; or, when `held`, all of them are write-locked by `cpu_id`
/// with the cpu in a step, and then the dead caller's lock step leaves the projection as it is.
pub(super) proof fn thread_exit_enter_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller: Option<RwLockThreadPtr>, dangling: bool,
    held: bool,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let root = krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0;
            &&& if held || root { cpu.wlocked_by_thread(cpu_id) && krnl.cpu_op.view().view()[cpu_id as int] is InStep } else { cpu.locking_thread() is None }
            &&& c.state is Running
            &&& !cpu.being_killed()
            &&& c.current_prc == Some(prc_ptr)
            &&& c.current_thrd == Some(thrd_ptr)
            &&& c.owning_ctn == ctn_ptr
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& root ==> krnl.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id) && krnl.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(0))
            &&& root ==> !krnl.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& if held { krnl.prc_mp.spec_index(prc_ptr).wlocked_by_thread(cpu_id) } else { krnl.prc_mp.spec_index(prc_ptr).locking_thread() is None }
            &&& !krnl.prc_mp.spec_index(prc_ptr).being_killed()
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& if held { thread.wlocked_by_thread(cpu_id) } else { thread.locking_thread() is None }
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& thread.view().owning_ctn == ctn_ptr
            &&& thread.view().caller == caller
        },
        held ==> caller is Some && dangling,
        caller matches Some(caller_ptr) ==> {
            let caller_thread = krnl.thrd_mp.spec_index(caller_ptr);
            &&& krnl.thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& if held { caller_thread.wlocked_by_thread(cpu_id) } else { caller_thread.locking_thread() is None }
            &&& !caller_thread.being_killed()
            &&& caller_thread.view().state.is_reply_waiting()
            &&& (caller_thread.view().state is DANGLING) == dangling
        },
    ensures
        thread_exit_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].caller == caller,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth,
        caller matches Some(caller_ptr) ==> kernel_k_to_kernel_u(*krnl).thrd_mp.dom().contains(caller_ptr),
        caller matches Some(caller_ptr) ==> (kernel_k_to_kernel_u(*krnl).thrd_mp[caller_ptr].state is DANGLING) == dangling,
        held ==> thread_exit_dangling_caller_locked_step(kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*krnl), cpu_id),
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_container_projection_at(krnl, ctn_ptr); kernel_process_projection_at(krnl, prc_ptr);
    if let Some(caller_ptr) = caller { kernel_thread_projection_at(krnl, caller_ptr); }
    if krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 { kernel_cpu_and_container_held_implies_u_cpu_and_container_held(krnl, cpu_id, ctn_ptr); }
    reveal(thread_exit_enter_step_pre);
    if held {
        let u = kernel_k_to_kernel_u(*krnl);
        let caller_ptr = caller->Some_0;
        let held_state = LockStateU::WriteLocked { writer: cpu_id };
        reveal(thread_exit_dangling_caller_locked_step);
        assert_seqs_equal!(u.cpu_arr, u.cpu_arr.update(cpu_id as int, CpuU { lock_state: held_state, op: CpuOpState::InStep, ..u.cpu_arr[cpu_id as int] }));
        assert_maps_equal!(u.prc_mp, u.prc_mp.insert(prc_ptr, ProcessU { lock_state: held_state, ..u.prc_mp[prc_ptr] }));
        assert_maps_equal!(u.thrd_mp, u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: held_state, ..u.thrd_mp[thrd_ptr] })
            .insert(caller_ptr, ThreadU { lock_state: held_state, ..u.thrd_mp[caller_ptr] }));
    }
}

/// Acquiring the caller's context locks (the cpu, already held with the container by a root process, the process, and the thread),
/// waking the live caller the thread serves, if any, and recording the progress is the enter step on `pre`/`post`.
pub(super) proof fn thread_exit_enter_step_from_u(
    pre: KernelU, locked: KernelU, woken: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, caller: Option<RwLockThreadPtr>,
)
    requires
        thread_exit_enter_step_pre(pre, cpu_id),
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        pre.thrd_mp[thrd_ptr].caller == caller,
        caller matches Some(caller_ptr) ==> !(pre.thrd_mp[caller_ptr].state is DANGLING),
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }),
        woken == match caller {
            Some(caller_ptr) => {
                let container = locked.thrd_mp[caller_ptr].owning_ctn;
                KernelU {
                    ctn_mp: locked.ctn_mp.insert(container, ContainerU {
                        run_queues: locked.ctn_mp[container].run_queues.update(cpu_id as int, locked.ctn_mp[container].run_queues[cpu_id as int].push(caller_ptr)),
                        ..locked.ctn_mp[container]
                    }),
                    thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..locked.thrd_mp[thrd_ptr] }).insert(caller_ptr, ThreadU {
                        state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(locked.thrd_mp[caller_ptr].state)), ..locked.thrd_mp[caller_ptr]
                    }),
                    ..locked
                }
            },
            None => locked,
        },
        post == (KernelU { thrd_mp: woken.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..woken.thrd_mp[thrd_ptr] }), ..woken }),
    ensures
        thread_exit_enter_step(pre, post, cpu_id),
{ reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); }

/// Locking the cpu, already held with the container by a root process, the process, and the running thread, then the dead caller, is
/// the lock step of a dead caller.
pub(super) proof fn thread_exit_dangling_caller_locked_step_from_u(
    pre: KernelU, held: KernelU, locked: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr,
)
    requires
        thrd_ptr != caller_ptr,
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        pre.thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp[caller_ptr].state is DANGLING,
        held == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }),
        locked == (KernelU { thrd_mp: held.thrd_mp.insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..held.thrd_mp[caller_ptr] }), ..held }),
    ensures thread_exit_dangling_caller_locked_step(pre, locked, cpu_id),
{ reveal(thread_exit_dangling_caller_locked_step); }

/// Freeing the dead caller from `entry`, the lock step of the dead caller from `pre`, then recording the progress, is the enter step on
/// `pre`/`post`.
pub(super) proof fn thread_exit_enter_dangling_caller_step_from_u(
    pre: KernelU, entry: KernelU, freed: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
)
    requires
        thrd_ptr != caller_ptr,
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        pre.thrd_mp[caller_ptr].state is DANGLING,
        thread_exit_dangling_caller_locked_step(pre, entry, cpu_id),
        freed == kernel_u_dead_thread_freed(KernelU { thrd_mp: entry.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..entry.thrd_mp[thrd_ptr] }), ..entry }, caller_ptr, None),
        post == (KernelU { thrd_mp: freed.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..freed.thrd_mp[thrd_ptr] }), ..freed }),
    ensures thread_exit_enter_step(pre, post, cpu_id),
{
    reveal(thread_exit_dangling_caller_locked_step); reveal(thread_exit_enter_step);
    let cpu = pre.cpu_arr[cpu_id as int];
    let prc_ptr = cpu.current_prc->Some_0;
    let process = pre.prc_mp[prc_ptr];
    let locked = KernelU {
        cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[thrd_ptr] }),
        ..pre
    };
    let woken = kernel_u_dead_thread_freed(KernelU { thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..locked.thrd_mp[thrd_ptr] }), ..locked }, caller_ptr, None);
    assert_maps_equal!(freed.thrd_mp, woken.thrd_mp);
    assert_maps_equal!(freed.ctn_mp, woken.ctn_mp);
}

/// A state holding the cpu, `ctn_ptr`, `prc_ptr`, and the running `thrd_ptr` of `ctn_ptr` that records
/// exit position `next` gives the drop step precondition.
pub(super) proof fn thread_exit_drop_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, next: EndpointIdx,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExit { next }),
    ensures
        thread_exit_drop_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_process_projection_at(krnl, prc_ptr); reveal(thread_exit_drop_step_pre);
}

/// Releasing descriptor `index`, the first one at or after the recorded position `next`, is the drop step on
/// `pre`/`post`.
pub(super) proof fn thread_exit_drop_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, next: EndpointIdx, index: EndpointIdx,
)
    requires
        thread_exit_drop_step_pre(pre, cpu_id),
        next <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& thread.syscall_progress == Some(SyscallProgress::ThreadExit { next })
            &&& forall|j: int| #![trigger thread.edp_descriptors[j]] next <= j < index ==> thread.edp_descriptors[j] is None
            &&& thread.edp_descriptors[index as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& pre.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre.edp_mp.spec_index(edp_ptr).owning_thrds.len() > 1
        },
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                edp_descriptors: pre.thrd_mp[thrd_ptr].edp_descriptors.update(index as int, None),
                syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..pre.thrd_mp[thrd_ptr]
            }),
            edp_mp: pre.edp_mp.insert(edp_ptr, EndpointU {
                owning_thrds: pre.edp_mp[edp_ptr].owning_thrds.remove((thrd_ptr, index)), ..pre.edp_mp[edp_ptr]
            }),
            ..pre
        }),
    ensures
        thread_exit_drop_step(pre, post, cpu_id),
{ reveal(thread_exit_drop_step); }

/// Releasing the endpoint whose last reference is descriptor `index`, the first one at or after the recorded position
/// `next`, is the release step on `pre`/`post`.
pub(super) proof fn thread_exit_release_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, next: EndpointIdx, index: EndpointIdx)
    requires
        next <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& thread.syscall_progress == Some(SyscallProgress::ThreadExit { next })
            &&& forall|j: int| #![trigger thread.edp_descriptors[j]] next <= j < index ==> thread.edp_descriptors[j] is None
        },
        kernel_u_endpoint_released(pre, post, thrd_ptr, index as int),
        post.thrd_mp == pre.thrd_mp.insert(thrd_ptr, ThreadU {
            edp_descriptors: pre.thrd_mp[thrd_ptr].edp_descriptors.update(index as int, None),
            syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..pre.thrd_mp[thrd_ptr]
        }),
    ensures
        thread_exit_release_step(pre, post, cpu_id),
{ reveal(thread_exit_release_step); }

/// A state holding the cpu, `ctn_ptr`, `prc_ptr`, and the running `thrd_ptr` that has released every
/// descriptor and has no caller gives the exit step precondition.
pub(super) proof fn thread_exit_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        {
            let process = krnl.prc_mp.spec_index(prc_ptr).view();
            let thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
            &&& thread.owning_ctn == ctn_ptr
            &&& thread.caller is None
            &&& thread.syscall_progress.view() is Some
            &&& forall|j: int| #![trigger thread.edp_descriptors.view()[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.edp_descriptors.view()[j] is None
            &&& if process.owned_thrds.view().len() == 1 {
                &&& thread.syscall_progress.view() == Some(SyscallProgress::ThreadExitTablesEmptied)
                &&& process.quota_4k == 0
                &&& process.quota_2m == 0
                &&& process.quota_1g == 0
                &&& thread.quota_4k == 0
                &&& thread.quota_2m == 0
                &&& thread.quota_1g == 0
            } else { thread.syscall_progress.view() matches Some(SyscallProgress::ThreadExit { .. }) }
        },
    ensures
        thread_exit_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth,
{
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    reveal(thread_exit_exit_step_pre);
}

/// Removing the exiting thread while releasing its process and its cpu, or, for the root process (`container_held`), while its cpu and
/// its container stay write-held for the release step that leaves `cpu_and_container_unlocked(post)`, is the exit step on `pre`/`post`.
pub(super) proof fn thread_exit_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    flushed_default_pcid: bool, container_held: bool,
)
    requires
        thread_exit_exit_step_pre(pre, cpu_id),
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        container_held == (pre.prc_mp[prc_ptr].depth == 0),
        container_held ==> container_release_step_pre(post, cpu_id),
        container_held ==> post.cpu_arr[cpu_id as int].op is InStep && post.ctn_mp[ctn_ptr].write_owner == pre.ctn_mp[ctn_ptr].write_owner,
        kernel_u_thread_exit_changed(KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..pre.cpu_arr[cpu_id as int] }),
            ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU {
                lock_state: if container_held { LockStateU::Unlocked } else { pre.ctn_mp[ctn_ptr].lock_state },
                write_owner: if container_held { None } else { pre.ctn_mp[ctn_ptr].write_owner },
                ..pre.ctn_mp[ctn_ptr]
            }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..pre.prc_mp[prc_ptr] }),
            ..pre
        }, if container_held { cpu_and_container_unlocked(post, cpu_id) } else { post }, cpu_id, thrd_ptr, flushed_default_pcid),
    ensures
        thread_exit_exit_step(pre, post, cpu_id),
{ reveal(thread_exit_exit_step); }

/// A state holding the cpu, `ctn_ptr`, `prc_ptr`, and the running `thrd_ptr`, the process's last thread
/// that has released every descriptor and has no caller, with the process's page table unlocked, gives the lock-table
/// step precondition.
pub(super) proof fn thread_exit_lock_table_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        {
            let process = krnl.prc_mp.spec_index(prc_ptr).view();
            let thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
            &&& thread.owning_prc == prc_ptr
            &&& thread.owning_ctn == ctn_ptr
            &&& thread.syscall_progress.view() matches Some(SyscallProgress::ThreadExit { .. })
            &&& thread.caller is None
            &&& forall|j: int| #![trigger thread.edp_descriptors.view()[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> thread.edp_descriptors.view()[j] is None
            &&& process.owned_thrds.view().len() == 1
            &&& !process.zombie
            &&& process.pt_ptr == pagetable
            &&& krnl.pt_mp.dom().contains(pagetable)
            &&& krnl.pt_mp.spec_index(pagetable).locking_thread() is None
        },
    ensures
        thread_exit_lock_table_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
    reveal(thread_exit_lock_table_step_pre);
}

/// Write-locking the page table `pagetable` of the running last thread's process `prc_ptr` and recording unflushed reclaim
/// progress from `pre` to `post`, then listing cpus stale for the table (`stale`), where `lctx` holds the cpu and the thread
/// in `pre` and `post_lctx` also the page table in `post`, is the lock-table step on the projections of `pre` and `stale`.
pub(super) proof fn thread_exit_lock_table_step_from_k(
    pre: &KernelK, post: &KernelK, stale: &KernelK, lctx: &LocalContext, post_lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        post_lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(pre, lctx),
        typed_lock_maps_aligned(post, post_lctx),
        typed_lock_map_contains_mode(post_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        *post == (KernelK { thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: Ghost(Some(SyscallProgress::ThreadExitReclaim { flushed: false })), ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_mp.spec_index(pagetable).view().higher == pre.pt_mp.spec_index(pagetable).view().higher,
        *stale == (KernelK { pt_mp: stale.pt_mp, ..*post }),
        kernel_k_to_kernel_u(*stale) == (KernelU { cpu_tlb: cpu_tlb_to_u(*stale), ..kernel_k_to_kernel_u(*post) }),
    ensures thread_exit_lock_table_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*stale), cpu_id),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(post, stale);
    post.thrd_mp.typed_lock_map_aligned_write_at(post_lctx.thread_lock_map(), post_lctx.thread_id(), thrd_ptr);
    post.pt_mp.typed_lock_map_aligned_write_at(post_lctx.pagetable_lock_map(), post_lctx.thread_id(), pagetable);
    assert(post.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(post_lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    kernel_cpu_thread_pagetable_lock_states_and_progress_changed_implies_u_step(pre, post, lctx, cpu_id, thrd_ptr, prc_ptr, pagetable);
    kernel_cpu_projection_at(pre, cpu_id);
    reveal(thread_exit_lock_table_step);
    let a = kernel_k_to_kernel_u(*pre);
    assert_seqs_equal!(a.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..a.cpu_arr[cpu_id as int] }),
        a.cpu_arr);
}

/// Releasing the PCI functions of the write-held page table `pagetable` of the running last thread's process `prc_ptr`
/// after the recorded flush from `pre` to `post`: a process with the IOMMU table `iommu_table` write-locks it, detaches
/// every function of the array and drops the table's DID with its IOTLB domain emptied; then every function of the array
/// becomes unowned and the array is emptied. This is the unown step after its precondition.
pub(super) proof fn thread_exit_unown_functions_step_from_k(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, post_lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>, detached: IommuRootTable,
)
    requires
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        post_lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(pre, lctx),
        typed_lock_maps_aligned(post, post_lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == iommu_table,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: true }),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        *post == (KernelK { irt: post.irt, iommu_tlb: post.iommu_tlb, it_mp: post.it_mp, pt_mp: post.pt_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { pci: post.pt_mp.spec_index(pagetable).view().higher.pci, ..pre.pt_mp.spec_index(pagetable).view().higher }),
        post.pt_mp.spec_index(pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        post.irt.view().owners() == if pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() == Set::<PciBdf>::empty() { pre.irt.view().owners() }
            else { pci_owners_after_release(pre.irt.view().owners(), pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom()) },
        iommu_table is None ==> post.irt.view().iommu_roots() == pre.irt.view().iommu_roots() && post.it_mp == pre.it_mp && post.iommu_tlb.view() == pre.iommu_tlb.view(),
        iommu_table matches Some(it) ==> {
            let table = pre.it_mp.spec_index(it);
            &&& table.locking_thread() is None
            &&& forall|b: usize, d: usize, f: usize| #![trigger detached.spec_index_iommu_root(b, d, f)] pci_bdf_valid(b, d, f) ==> detached.spec_index_iommu_root(b, d, f)
                == if pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom().contains((b, d, f)) { None } else { pre.irt.view().spec_index_iommu_root(b, d, f) }
            &&& post.irt.view().iommu_roots() == detached.iommu_roots()
            &&& post.it_mp.unchanged_except(&pre.it_mp, it)
            &&& typed_lock_map_contains_mode(post_lctx.iommu_table_lock_map(), it, TypedLockMode::Write)
            &&& post.it_mp.spec_index(it).view() == (IommuTable { did: None, ..table.view() })
            &&& table.view().did matches Some(did) ==> post.iommu_tlb.view() == pre.iommu_tlb.view().insert(did, SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
            &&& table.view().did is None ==> post.iommu_tlb.view() == pre.iommu_tlb.view()
        },
    ensures
        thread_exit_unown_functions_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        thread_exit_unown_functions_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
        iommu_table is Some || pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() != Set::<PciBdf>::empty() ==> kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, thrd_ptr); kernel_container_projection_at(pre, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_process_projection_at(pre, prc_ptr);
    let table = kernel_k_to_kernel_u(*pre).prc_mp[prc_ptr].pt->Some_0;
    assert_maps_equal!(table.mapping_4k, Map::empty()); assert_maps_equal!(table.mapping_2m, Map::empty()); assert_maps_equal!(table.mapping_1g, Map::empty()); assert_maps_equal!(table.pt_window_locks, Map::empty());
    kernel_pci_functions_released_implies_u_step(pre, post, post_lctx, cpu_id, prc_ptr, pagetable, iommu_table, detached);
    reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step);
}

/// A state holding the cpu, `ctn_ptr`, `prc_ptr` with its page table `pagetable`, and the running `thrd_ptr` that
/// records unflushed reclaim progress gives the reclaim precondition of a table-hidden step and shows the process's page table.
pub(super) proof fn thread_exit_table_hidden_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot,
)
    requires
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
    ensures
        thread_exit_reclaim_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt is Some,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    reveal(thread_exit_reclaim_step_pre);
}

/// Dropping from the shown page table of the running thread's process `prc_ptr` every 4K, 2M and 1G mapping and every window
/// lock under L4 entry `l4i`, and nothing else, is a table-hidden step on `pre`/`post`.
pub(super) proof fn thread_exit_table_hidden_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, l4i: L4Index)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        pre.prc_mp[prc_ptr].pt is Some,
        ({
            let table = pre.prc_mp[prc_ptr].pt->Some_0;
            &&& forall|va: VAddr| #![trigger table.mapping_4k.dom().contains(va)] table.mapping_4k.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|va: VAddr| #![trigger table.mapping_2m.dom().contains(va)] table.mapping_2m.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|va: VAddr| #![trigger table.mapping_1g.dom().contains(va)] table.mapping_1g.dom().contains(va) ==> l4i <= spec_v2l4index(va)
            &&& forall|w: WindowVa| #![trigger table.pt_window_locks.dom().contains(w)] table.pt_window_locks.dom().contains(w) ==> l4i <= spec_v2l4index(w.va)
        }),
        ({
            let table = pre.prc_mp[prc_ptr].pt->Some_0;
            post == (KernelU {
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    pt: if pre.prc_mp[prc_ptr].pt is Some {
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
                    ..pre.prc_mp[prc_ptr]
                }),
                ..pre
            })
        }),
    ensures process_pagetable_lowest_l4_hidden(pre, post, prc_ptr),
{
    reveal(process_pagetable_lowest_l4_hidden);
    let o = pre.prc_mp[prc_ptr].pt->Some_0;
    let n = post.prc_mp[prc_ptr].pt->Some_0;
    assert_maps_equal!(n.mapping_4k, o.mapping_4k.restrict(n.mapping_4k.dom()));
    assert_maps_equal!(n.mapping_2m, o.mapping_2m.restrict(n.mapping_2m.dom()));
    assert_maps_equal!(n.mapping_1g, o.mapping_1g.restrict(n.mapping_1g.dom()));
    assert_maps_equal!(n.pt_window_locks, o.pt_window_locks.restrict(n.pt_window_locks.dom()));
}

/// The steps `steps[before_len + k]` for `k < count`, each recorded across hiding user L4 entry `hidden[k].0` of the page table
/// `pagetable` of the running last thread's process from `hidden[k].1` to `hidden[k].2`, where `hidden[k].1` keeps every cpu,
/// process and thread that `lctx` holds as in `entry`, extend the partial trace that starts at `start` and ends at `before_len`.
pub(super) proof fn thread_exit_table_hidden_steps_implies_partial_trace(
    steps: Seq<KernelStep>, start: int, before_len: int, pre: KernelU, hidden: Seq<(L4Index, KernelK, KernelK)>, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, count: int,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before_len,
        0 <= count <= hidden.len(),
        before_len + hidden.len() <= steps.len(),
        thread_exit_partial_trace(steps.subrange(start, before_len), pre, cpu_id),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        entry.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.prc_mp.dom().contains(prc_ptr),
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        forall|k: int| #![trigger hidden[k]] 0 <= k < hidden.len() ==> {
            &&& steps[before_len + k] == (KernelStep { old_u: kernel_k_to_kernel_u(hidden[k].1), new_u: kernel_k_to_kernel_u(hidden[k].2) })
            &&& process_pagetable_wf(hidden[k].1.prc_mp, hidden[k].1.pt_mp)
            &&& hide_user_l4_entry_eof_transition_framing(hidden[k].1, hidden[k].2, pagetable, hidden[k].0)
            &&& hidden[k].1.pt_mp.dom().contains(pagetable)
            &&& hidden[k].1.inv()
            &&& forall|i4: L4Index| #![trigger whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).spec_resolve_mapping_l4(i4)]
                whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).kernel_l4_end() <= i4 && i4 < hidden[k].0
                    ==> whole_pagetable(hidden[k].1.pt_mp, hidden[k].1.pt_lower.view(), pagetable).spec_resolve_mapping_l4(i4) is None
            &&& typed_lock_maps_aligned(&hidden[k].1, lctx)
            &&& held_cpus_unchanged(entry.cpu_arr, hidden[k].1.cpu_arr, lctx) && held_processes_unchanged(entry.prc_mp, hidden[k].1.prc_mp, lctx)
            &&& held_threads_unchanged(entry.thrd_mp, hidden[k].1.thrd_mp, lctx)
        },
    ensures thread_exit_partial_trace(steps.subrange(start, before_len + count), pre, cpu_id),
    decreases count,
{
    if count > 0 {
        let h = hidden[count - 1];
        thread_exit_table_hidden_steps_implies_partial_trace(steps, start, before_len, pre, hidden, entry, lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, count - 1);
        process_pagetable_wf_process_at(h.1.prc_mp, h.1.pt_mp, prc_ptr);
        hide_user_l4_entries_hide_step_from_k(&h.1, &h.2, pagetable, h.0);
        thread_exit_table_hidden_step_pre_from_k(&h.1, lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable);
        pagetable_user_roots_below_unresolved_implies_u_pagetable_keys_at_or_above(&h.1, pagetable, h.0);
        thread_exit_table_hidden_step_from_u(kernel_k_to_kernel_u(h.1), kernel_k_to_kernel_u(h.2), cpu_id, prc_ptr, thrd_ptr, h.0);
        reveal(thread_exit_partial_trace);
    }
}

/// A state holding the cpu, `ctn_ptr`, `prc_ptr` with its page table `pagetable` and IOMMU table
/// `iommu_table`, and the running `thrd_ptr` that records flushed reclaim progress gives the reclaim precondition of
/// an IOMMU leaf step.
pub(super) proof fn thread_exit_iommu_leaf_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot,
)
    requires
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: true }),
    ensures
        thread_exit_reclaim_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].it is Some,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].it->Some_0.lock_state is WriteLocked,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    reveal(thread_exit_reclaim_step_pre);
}

/// Removing the present 4K leaf `iova` of the write-held, detached IOMMU table `iommu_table` of `prc_ptr` from `pre` to
/// `post`, with page, 4K-allocator, and `thrd_ptr` bookkeeping, where `post` holds the cpu, `ctn_ptr`, `prc_ptr`
/// with its page table `pagetable`, and the running `thrd_ptr` that records flushed reclaim progress, is an IOMMU leaf step
/// after its reclaim precondition, and changes the projection.
pub(super) proof fn thread_exit_iommu_leaf_step_from_k(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot, iova: VAddr, indices: (L4Index, L3Index, L2Index, L1Index),
)
    requires
        lctx.cpu_id() == cpu_id, post.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(post, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        post.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        post.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        post.prc_mp.dom().contains(prc_ptr),
        !post.prc_mp.spec_index(prc_ptr).view().zombie,
        post.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        post.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        post.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        post.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: true }),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.it_mp.dom().contains(iommu_table),
        pre.it_mp.spec_index(iommu_table).view().prc_ptr == prc_ptr,
        *post == (KernelK { it_mp: post.it_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table),
        post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread(),
        post.it_mp.spec_index(iommu_table).view().prc_ptr == prc_ptr,
        post.it_mp.spec_index(iommu_table).view().did == pre.it_mp.spec_index(iommu_table).view().did,
        pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova),
        pre.it_mp.spec_index(iommu_table).view().mapping_4k()[iova].present,
        pre.it_mp.spec_index(iommu_table).view().inv(),
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        iova == spec_index2va(indices),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && !spec_l4_index_path_le(indices, (l4i, l3i, l2i, l1i))
                ==> !pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        post.it_mp.spec_index(iommu_table).view().mapping_4k() == pre.it_mp.spec_index(iommu_table).view().mapping_4k().remove(iova),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &KernelK { it_mp: pre.it_mp, ..*post }),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        thread_exit_reclaim_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        thread_exit_iommu_leaf_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    thread_exit_iommu_leaf_step_pre_from_k(post, lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, iommu_table);
    kernel_iommu_table_4k_mapping_removed_implies_u_step(pre, post, iommu_table, iova, thrd_ptr);
    iommu_table_least_4k_leaf_dropped_implies_kernel_u_process_iommu_leaf_removed(pre, post, lctx, iommu_table, iova, indices);
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step);
}

/// A state holding the cpu, `ctn_ptr`, `prc_ptr` with its page table `pagetable` of PCID `pcid`, and the
/// running `thrd_ptr` that records unflushed reclaim progress, where the page table keeps no mapping and no window lock,
/// gives the flush step precondition.
pub(super) proof fn thread_exit_flush_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, pcid: Pcid,
)
    requires
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        krnl.pt_mp.dom().contains(pagetable),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
    ensures
        thread_exit_flush_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pcid == pcid,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    let table = kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt->Some_0;
    assert_maps_equal!(table.mapping_4k, Map::empty()); assert_maps_equal!(table.mapping_2m, Map::empty()); assert_maps_equal!(table.mapping_1g, Map::empty()); assert_maps_equal!(table.pt_window_locks, Map::empty());
    reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre);
}

/// Recording the flush and releasing this cpu's read hold on the cpu set of the thread's container is the record flush step
/// on `pre`/`post`.
pub(super) proof fn thread_exit_record_flush_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        pre.ctn_mp[ctn_ptr].cpu_set_lock.read_held_by(cpu_id),
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: true }), ..pre.thrd_mp[thrd_ptr] }),
            ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: pre.ctn_mp[ctn_ptr].cpu_set_lock.without_reader(cpu_id), ..pre.ctn_mp[ctn_ptr] }),
            ..pre
        }),
    ensures
        thread_exit_record_flush_step(pre, post, cpu_id),
{ reveal(thread_exit_record_flush_step); }

/// Recording the flush (`pre` to `post`) by the running thread `thrd_ptr` of the process `prc_ptr` with PCID `pcid`,
/// once its page table `pagetable` keeps no mapping and no window lock, where `pre` extends the step's start `snap` by page-table
/// ghost state and by this cpu's released read hold on the cpu set of its container, is a middle step on `snap`/`post`.
pub(super) proof fn thread_exit_flush_recorded_implies_record_flush_step(
    snap: &KernelK, pre: &KernelK, lctx: &LocalContext, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, pcid: Pcid,
)
    requires
        lctx.cpu_id() == cpu_id, pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(pre, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        pre.pt_mp.dom().contains(pagetable),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        *pre == (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, cpu_set_mp: pre.cpu_set_mp, ..*snap }),
        pre.pt_mp.dom() == snap.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(pt)] snap.pt_mp.dom().contains(pt) ==> {
            &&& pre.pt_mp.spec_index(pt).locking_thread() == snap.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_1g()
            &&& pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == snap.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).lower.pt_window_locks
        },
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.cpu_set_mp.unchanged_except(&snap.cpu_set_mp, pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed() == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
        snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().read_held_by(cpu_id),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u()
            == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().without_reader(cpu_id),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: true }),
    ensures thread_exit_middle_step(KernelStep { old_u: kernel_k_to_kernel_u(*snap), new_u: kernel_k_to_kernel_u(*post) }, cpu_id),
{
    kernel_cpu_tlb_flushed_cpu_set_runlocked_and_progress_changed_implies_u_step(snap, pre, post, cpu_id, ctn_ptr, thrd_ptr);
    thread_exit_flush_step_pre_from_k(pre, lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, pcid);
    assert(thread_exit_flush_step_pre(kernel_k_to_kernel_u(*snap), cpu_id)) by { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); };
    thread_exit_record_flush_step_from_u(kernel_k_to_kernel_u(*snap), kernel_k_to_kernel_u(*post), cpu_id, thrd_ptr, ctn_ptr);
}

/// A state holding the cpu, `ctn_ptr`, `prc_ptr` with its page table `pagetable`, which keeps no PCI function, and the
/// running `thrd_ptr` whose progress is followed by returning its `size` quota gives the quota step precondition.
pub(super) proof fn thread_exit_return_quota_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, size: PageSize,
)
    requires
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.pt_mp.dom().contains(pagetable),
        krnl.pt_mp.spec_index(pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        krnl.prc_mp.spec_index(prc_ptr).view().it_ptr is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger krnl.it_mp.spec_index(krnl.prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !krnl.it_mp.spec_index(krnl.prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        thread_exit_quota_progress_after(krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0) == Some(SyscallProgress::ThreadExitQuota { returned: size }),
    ensures
        thread_exit_return_quota_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].syscall_progress == krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    assert_maps_equal!(kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt->Some_0.pci_functions, Map::empty());
    if krnl.prc_mp.spec_index(prc_ptr).view().it_ptr is Some { kernel_iommu_table_4k_unmapped_projection_at(krnl, prc_ptr); }
    reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre);
}

/// Returning the `size` quota of the running last thread and of its process to their container is the quota step on
/// `pre`/`post`.
pub(super) proof fn thread_exit_return_quota_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, size: PageSize)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].syscall_progress is Some,
        thread_exit_quota_progress_after(pre.thrd_mp[thrd_ptr].syscall_progress->Some_0) == Some(SyscallProgress::ThreadExitQuota { returned: size }),
        ({
            let thread = pre.thrd_mp[thrd_ptr];
            let process = pre.prc_mp[thread.owning_prc];
            let container = pre.ctn_mp[thread.owning_ctn];
            let progress = Some(SyscallProgress::ThreadExitQuota { returned: size });
            post == (KernelU {
                ctn_mp: pre.ctn_mp.insert(thread.owning_ctn, match size {
                    PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k + thread.quota_4k) as usize, ..container },
                    PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m + thread.quota_2m) as usize, ..container },
                    PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g + thread.quota_1g) as usize, ..container },
                }),
                prc_mp: pre.prc_mp.insert(thread.owning_prc, match size {
                    PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
                    PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
                    PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, match size {
                    PageSize::SZ4k => ThreadU { quota_4k: 0, syscall_progress: progress, ..thread },
                    PageSize::SZ2m => ThreadU { quota_2m: 0, syscall_progress: progress, ..thread },
                    PageSize::SZ1g => ThreadU { quota_1g: 0, syscall_progress: progress, ..thread },
                }),
                ..pre
            })
        }),
    ensures
        thread_exit_return_quota_step(pre, post, cpu_id),
{ reveal(thread_exit_return_quota_step); }

/// A state holding the cpu, `ctn_ptr`, `prc_ptr` with its page table `pagetable` and IOMMU table
/// `iommu_table`, and the running `thrd_ptr` that has returned every quota size, where the page table keeps no
/// mapping, no window lock and no PCI function and the IOMMU table no 4K leaf, gives the unlock-table step precondition.
pub(super) proof fn thread_exit_unlock_table_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>,
)
    requires
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0 ==> typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(prc_ptr).view().it_ptr == iommu_table,
        krnl.pt_mp.dom().contains(pagetable),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g }),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        krnl.pt_mp.spec_index(pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        iommu_table matches Some(it) ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger krnl.it_mp.spec_index(it).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !krnl.it_mp.spec_index(it).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
    ensures
        thread_exit_unlock_table_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
{
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, ctn_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    let table = kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt->Some_0;
    assert_maps_equal!(table.mapping_4k, Map::empty()); assert_maps_equal!(table.mapping_2m, Map::empty()); assert_maps_equal!(table.mapping_1g, Map::empty()); assert_maps_equal!(table.pt_window_locks, Map::empty());
    assert_maps_equal!(table.pci_functions, Map::empty());
    if iommu_table is Some { kernel_iommu_table_4k_unmapped_projection_at(krnl, prc_ptr); }
    reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre);
}

/// Unlocking the reclaimed page table and IOMMU table once every quota size is returned is the unlock-table step on
/// `pre`/`post`.
pub(super) proof fn thread_exit_unlock_table_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitTablesEmptied), ..pre.thrd_mp[thrd_ptr] }),
            prc_mp: pre.prc_mp.insert(pre.thrd_mp[thrd_ptr].owning_prc, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..pre.prc_mp[pre.thrd_mp[thrd_ptr].owning_prc].pt->Some_0 }),
                it: match pre.prc_mp[pre.thrd_mp[thrd_ptr].owning_prc].it {
                    Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }),
                    None => None,
                },
                ..pre.prc_mp[pre.thrd_mp[thrd_ptr].owning_prc]
            }),
            ..pre
        }),
    ensures
        thread_exit_unlock_table_step(pre, post, cpu_id),
{ reveal(thread_exit_unlock_table_step); }

/// The steps recorded after `before`, the enter step, after the dead caller's lock step from `pre` when freeing it drained the 4K
/// cache first, are the partial trace after entering.
pub(super) proof fn thread_exit_trace_enter_step(trace: Seq<KernelStep>, before: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId)
    requires
        trace.len() == before.len() + 1 || trace.len() == before.len() + 2,
        trace[before.len() as int].old_u == pre,
        thread_exit_enter_step_pre(pre, cpu_id),
        trace.len() == before.len() + 2 ==> thread_exit_dangling_caller_locked_step(pre, trace[before.len() as int].new_u, cpu_id),
        thread_exit_enter_step_pre(trace.last().old_u, cpu_id),
        thread_exit_enter_step(trace.last().old_u, trace.last().new_u, cpu_id),
    ensures
        thread_exit_partial_trace(trace.subrange(before.len() as int, trace.len() as int), pre, cpu_id),
        thread_exit_reclaim_count(trace.subrange(before.len() as int, trace.len() as int), cpu_id) == 0,
{
    reveal(thread_exit_partial_trace); reveal_with_fuel(thread_exit_reclaim_count, 3); reveal(thread_exit_enter_step_pre);
    if trace.len() == before.len() + 1 {
        let thrd_ptr = pre.cpu_arr[cpu_id as int].current_thrd->Some_0;
        assert(!thread_exit_dangling_caller_locked_step(pre, trace.last().new_u, cpu_id)) by {
            reveal(thread_exit_enter_step_pre); reveal(thread_exit_dangling_caller_locked_step);
            assert(trace.last().new_u.thrd_mp[thrd_ptr].syscall_progress is Some) by { reveal(thread_exit_enter_step); };
        };
    }
}

/// A middle step pushed after the partial trace that starts at `start` extends it. It adds at most one reclaim step, and
/// none when it drops a descriptor or locks the tables.
pub(super) proof fn thread_exit_trace_push(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, step_pre: KernelU, step_post: KernelU, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        thread_exit_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id),
        steps.view() == before.push(KernelStep { old_u: step_pre, new_u: step_post }),
        thread_exit_middle_step(KernelStep { old_u: step_pre, new_u: step_post }, cpu_id),
    ensures
        thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id),
        thread_exit_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id) + 1,
        thread_exit_drop_step_pre(step_pre, cpu_id) || thread_exit_lock_table_step_pre(step_pre, cpu_id)
            ==> thread_exit_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id),
{
    reveal(thread_exit_partial_trace);
    let step = KernelStep { old_u: step_pre, new_u: step_post };
    assert(steps.view().subrange(start, steps.view().len() as int) =~= before.subrange(start, before.len() as int).push(step));
    trace_push_implies_thread_exit_reclaim_count_step_added(before.subrange(start, before.len() as int), step, cpu_id);
    if thread_exit_drop_step_pre(step_pre, cpu_id) || thread_exit_lock_table_step_pre(step_pre, cpu_id) {
        assert(!thread_exit_reclaim_phase_step(step, cpu_id)) by { reveal(thread_exit_drop_step_pre); reveal(thread_exit_lock_table_step_pre); };
    }
}

/// TLB flushes of the PCID of the running last thread's process, recorded after the partial trace that starts at
/// `start` while the thread's held objects keep their projection at `entry`, extend it.
pub(super) proof fn thread_exit_trace_from_tlb_flush(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, entry: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    ctn_ptr: RwLockContainerPtr, pcid: Pcid, entry_k: &KernelK, root: bool,
)
    requires
        entry == kernel_k_to_kernel_u(*entry_k),
        entry_k.prc_mp.dom().contains(prc_ptr),
        root == (entry_k.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        0 <= start <= before.len() <= steps.view().len(),
        thread_exit_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        thread_exit_flush_step_pre(entry, cpu_id),
        entry.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        entry.thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        entry.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        entry.prc_mp[prc_ptr].pcid == pcid,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            &&& steps.view()[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, steps.view()[j].new_u, pcid, Some(ctn_ptr))
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry.thrd_mp[thrd_ptr]
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].lock_state == entry.prc_mp[prc_ptr].lock_state
            &&& old_u.prc_mp[prc_ptr].pt == entry.prc_mp[prc_ptr].pt
            &&& old_u.prc_mp[prc_ptr].pcid == entry.prc_mp[prc_ptr].pcid
            &&& old_u.prc_mp[prc_ptr].depth == entry.prc_mp[prc_ptr].depth
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
            &&& !(old_u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& root ==> old_u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& old_u.kernel_l4_end == entry.kernel_l4_end
        },
    ensures
        thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id),
{
    reveal(thread_exit_partial_trace); reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); kernel_process_projection_at(entry_k, prc_ptr);
    let trace = steps.view().subrange(start, steps.view().len() as int);
    let old_trace = before.subrange(start, before.len() as int);
    let first = if thread_exit_dangling_caller_locked_step(pre, trace[0].new_u, cpu_id) { 1int } else { 0int };
    assert forall|j: int| #![trigger trace[j]] first < j < trace.len()
        implies thread_exit_middle_step(trace[j], cpu_id) by { if start + j < before.len() { assert(trace[j] == old_trace[j]); } };
}

/// Quota refunds to the container chain of the running last thread after the flush is recorded, pushed after the
/// partial trace that starts at `start`, extend it.
pub(super) proof fn thread_exit_trace_from_refund(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    ctn_ptr: RwLockContainerPtr, entry_k: &KernelK, root: bool,
)
    requires
        entry_k.prc_mp.dom().contains(prc_ptr),
        root == (entry_k.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        index_valid(NUM_CPUS, cpu_id),
        0 <= start <= before.len() <= steps.view().len(),
        thread_exit_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            &&& kernel_u_container_quota_4k_increased(old_u, steps.view()[j].new_u, ctn_ptr) || kernel_u_container_quota_2m_increased(old_u, steps.view()[j].new_u, ctn_ptr)
                || kernel_u_container_quota_1g_increased(old_u, steps.view()[j].new_u, ctn_ptr)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr
            &&& old_u.thrd_mp[thrd_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::ThreadExitReclaim { flushed: true })
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].lock_state is WriteLocked
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is WriteLocked
            &&& old_u.prc_mp[prc_ptr].depth == kernel_k_to_kernel_u(*entry_k).prc_mp[prc_ptr].depth
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
            &&& root ==> old_u.ctn_mp[ctn_ptr].lock_state is WriteLocked
        },
    ensures
        thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id),
{
    reveal(thread_exit_partial_trace); reveal(thread_exit_reclaim_step_pre); kernel_process_projection_at(entry_k, prc_ptr);
    assert forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len()
        implies thread_exit_refund_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id) by { thread_exit_refund_step_from_u(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id); };
    let trace = steps.view().subrange(start, steps.view().len() as int);
    let old_trace = before.subrange(start, before.len() as int);
    let first = if thread_exit_dangling_caller_locked_step(pre, trace[0].new_u, cpu_id) { 1int } else { 0int };
    assert forall|j: int| #![trigger trace[j]] first < j < trace.len()
        implies thread_exit_middle_step(trace[j], cpu_id) by { if start + j < before.len() { assert(trace[j] == old_trace[j]); } };
}

/// Growing the 4K, 2M, or 1G quota of the running thread's container or of one of its ancestors, and nothing else, is a refund step.
pub(super) proof fn thread_exit_refund_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        kernel_u_container_quota_4k_increased(pre, post, pre.thrd_mp.spec_index(pre.cpu_arr[cpu_id as int].current_thrd->Some_0).owning_ctn)
            || kernel_u_container_quota_2m_increased(pre, post, pre.thrd_mp.spec_index(pre.cpu_arr[cpu_id as int].current_thrd->Some_0).owning_ctn)
            || kernel_u_container_quota_1g_increased(pre, post, pre.thrd_mp.spec_index(pre.cpu_arr[cpu_id as int].current_thrd->Some_0).owning_ctn),
    ensures thread_exit_refund_step(pre, post, cpu_id),
{ reveal(thread_exit_refund_step); }

/// The exit step pushed after the partial trace that starts at `start` completes the trace from entering of an exit of a process other
/// than its container's root process.
pub(super) proof fn thread_exit_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        thread_exit_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id),
        thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= process_tables_step_bound(),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: post }),
        thread_exit_exit_step_pre(finish_pre, cpu_id),
        thread_exit_exit_step(finish_pre, post, cpu_id),
    ensures
        thread_exit_entered_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, false),
{
    reveal(thread_exit_entered_trace); reveal(thread_exit_partial_trace);
    let trace = steps.view().subrange(start, steps.view().len() as int);
    assert_seqs_equal!(trace, before.subrange(start, before.len() as int).push(KernelStep { old_u: finish_pre, new_u: post }));
    assert_seqs_equal!(trace.drop_last(), before.subrange(start, before.len() as int));
}

/// The exit step of the container's root process, which keeps the cpu and the container held, and the container release step,
/// pushed after the partial trace that starts at `start`, complete the trace from entering of its exit.
pub(super) proof fn thread_exit_trace_release_step(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, exited: KernelU, release_pre: KernelU, post: KernelU, cpu_id: CpuId,
)
    requires
        0 <= start <= before.len(),
        thread_exit_partial_trace(before.subrange(start, before.len() as int), pre, cpu_id),
        thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id) <= process_tables_step_bound(),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: exited }).push(KernelStep { old_u: release_pre, new_u: post }),
        thread_exit_exit_step_pre(finish_pre, cpu_id),
        thread_exit_exit_step(finish_pre, exited, cpu_id),
        container_release_step_pre(release_pre, cpu_id),
        container_release_step(release_pre, post, cpu_id),
    ensures
        thread_exit_entered_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, true),
{
    reveal(thread_exit_entered_trace); reveal(thread_exit_partial_trace);
    let trace = steps.view().subrange(start, steps.view().len() as int);
    assert_seqs_equal!(trace, before.subrange(start, before.len() as int).push(KernelStep { old_u: finish_pre, new_u: exited }).push(KernelStep { old_u: release_pre, new_u: post }));
    assert_seqs_equal!(trace.subrange(0, trace.len() - 2), before.subrange(start, before.len() as int));
}

/// For the container's root process (`root`), the container lock step from the entry state `pre` followed by the trace from entering
/// that starts at `mid`, and for any other process the trace from entering that starts at `pre`, is the complete trace of an exit
/// with at most `bound` steps.
pub(super) proof fn thread_exit_trace_from_entered(trace: Seq<KernelStep>, pre: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId, root: bool, bound: nat)
    requires
        trace.len() <= bound,
        pre.cpu_arr[cpu_id as int].state is Running,
        !pre.cpu_arr[cpu_id as int].being_killed,
        thread_exit_syscall_result(pre, cpu_id) is CpuIdle,
        root == (pre.prc_mp[pre.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0),
        root ==> {
            &&& 1 <= trace.len()
            &&& trace[0].old_u == pre
            &&& container_lock_step_pre(pre, cpu_id)
            &&& container_lock_step(pre, trace[0].new_u, cpu_id)
            &&& thread_exit_entered_trace(trace.subrange(1, trace.len() as int), mid, post, cpu_id, true)
        },
        !root ==> mid == pre && thread_exit_entered_trace(trace, pre, post, cpu_id, false),
    ensures thread_exit_syscall_trace(trace, pre, post, cpu_id, bound),
{
    reveal(thread_exit_syscall_trace);
    if root {
        let rest = trace.subrange(1, trace.len() as int);
        reveal(thread_exit_entered_trace); reveal(thread_exit_partial_trace);
        assert(rest.subrange(0, rest.len() - 2)[0] == trace[1]);
    }
}

/// A call rejected on a cpu of `krnl` no longer Running or marked, or for a refused thread its killer has marked, records no step.
pub(super) proof fn thread_exit_trace_stutter(trace: Seq<KernelStep>, krnl: &KernelK, cpu_id: CpuId, bound: nat)
    requires
        index_valid(NUM_CPUS, cpu_id),
        trace.len() == 0,
        !(krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running) || krnl.cpu_arr.spec_index(cpu_id).view().being_killed()
            || thread_exit_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id) is ErrorThreadKilled,
    ensures
        thread_exit_syscall_trace(trace, kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*krnl), cpu_id, bound),
{ kernel_cpu_projection_at(krnl, cpu_id); reveal(thread_exit_syscall_trace); }

/// A step pushed onto a nonempty trace adds one reclaim step exactly when it starts while the thread reclaims or returns quota.
pub(super) proof fn trace_push_implies_thread_exit_reclaim_count_step_added(trace: Seq<KernelStep>, step: KernelStep, cpu_id: CpuId)
    requires 1 <= trace.len(),
    ensures thread_exit_reclaim_count(trace.push(step), cpu_id) == thread_exit_reclaim_count(trace, cpu_id) + if thread_exit_reclaim_phase_step(step, cpu_id) { 1nat } else { 0nat },
{ reveal(thread_exit_reclaim_count); assert(trace.push(step).drop_last() =~= trace); }

/// Extending `before` to `after` adds at most as many reclaim steps after `start` as it adds steps.
pub(super) proof fn steps_extended_implies_thread_exit_reclaim_count_le_len_added(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
    ensures
        before.len() <= after.len(),
        thread_exit_reclaim_count(after.subrange(start, after.len() as int), cpu_id) <= thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id) + (after.len() - before.len()),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert(after.subrange(start, after.len() as int) =~= before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_implies_thread_exit_reclaim_count_le_len_added(before, shorter, start, cpu_id);
        reveal(thread_exit_reclaim_count);
        assert(after.subrange(start, after.len() as int).drop_last() =~= shorter.subrange(start, shorter.len() as int));
    }
}

/// Extending `before` to `after` with steps that all start outside reclaiming keeps the reclaim count after `start`.
pub(super) proof fn steps_extended_outside_reclaim_phase_implies_thread_exit_reclaim_count_unchanged(before: Seq<KernelStep>, after: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, after),
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> !thread_exit_reclaim_phase_step(after[j], cpu_id),
    ensures thread_exit_reclaim_count(after.subrange(start, after.len() as int), cpu_id) == thread_exit_reclaim_count(before.subrange(start, before.len() as int), cpu_id),
    decreases after.len() - before.len(),
{
    reveal(kernel_steps_prefix_unchanged);
    if after.len() == before.len() { assert(after.subrange(start, after.len() as int) =~= before.subrange(start, before.len() as int)); }
    else {
        let shorter = after.drop_last();
        steps_extended_outside_reclaim_phase_implies_thread_exit_reclaim_count_unchanged(before, shorter, start, cpu_id);
        reveal(thread_exit_reclaim_count);
        assert(after.subrange(start, after.len() as int).drop_last() =~= shorter.subrange(start, shorter.len() as int));
    }
}
} // verus!
