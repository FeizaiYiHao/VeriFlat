use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_zombie_spec::thread_exit_running_to_zombie_eof_transition_framing;

verus! {
/// The refused running thread `thrd_ptr`, now a zombie, and its idle cpu `cpu_id` keep every kernel invariant: the refusal's mark, on the
/// container of a root process and on the process otherwise, is the zombie's killer.
pub(super) proof fn thread_exit_running_to_zombie_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        if pre.thrd_mp.spec_index(thrd_ptr).view().prc_depth == 0 { pre.ctn_mp.spec_index(ctn_ptr).being_killed() } else { pre.prc_mp.spec_index(prc_ptr).being_killed() },
        thread_exit_running_to_zombie_eof_transition_framing(pre, post, cpu_id, thrd_ptr),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(thrd_ptr).is_init(),
        post.thrd_mp.spec_index(thrd_ptr).view().inv(),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
    ensures post.inv(),
{
    reveal(thread_exit_running_to_zombie_eof_transition_framing);
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf);
    };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    thread_exit_running_to_zombie_eof_process(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id); };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(thread_exit_running_to_zombie_eof_transition_framing); cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()); halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post); };
}

/// `thread_exit_running_to_zombie_eof` for the process-management invariant.
proof fn thread_exit_running_to_zombie_eof_process(pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        if pre.thrd_mp.spec_index(thrd_ptr).view().prc_depth == 0 { pre.ctn_mp.spec_index(ctn_ptr).being_killed() } else { pre.prc_mp.spec_index(prc_ptr).being_killed() },
        thread_exit_running_to_zombie_eof_transition_framing(pre, post, cpu_id, thrd_ptr),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(thrd_ptr).is_init(),
        post.thrd_mp.spec_index(thrd_ptr).view().inv(),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
    ensures post.process_management_inv(),
{
    reveal(thread_exit_running_to_zombie_eof_transition_framing);
    assert({
        &&& container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)
        &&& process_cpu_wf(post.prc_mp, post.cpu_arr)
        &&& thread_cpu_wf(post.thrd_mp, post.cpu_arr)
    }) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by {
        reveal(thread_zombie_wf); container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, thrd_ptr); process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, thrd_ptr);
    };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
    assert({
        &&& thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)
        &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
        &&& process_thread_wf(post.prc_mp, post.thrd_mp)
    }) by { reveal(thread_scheduler_wf); reveal(container_thread_wf); reveal(process_thread_wf); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_queue_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(container_thread_endpoint_wf); };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
}

/// The refused exit, from the entry state `snap`, through `entry` (the cpu write-held), `locked` (the thread and the default-PCID needflush
/// cell write-held too), and `mid` (the zombie on an idle cpu), to `post` (every lock released), changes the kernel state as
/// `kernel_running_thread_to_zombie_implies_u_step` asks of a zombie step from `snap` to `post`.
pub(super) proof fn thread_exit_running_to_zombie_eof_fields(snap: KernelK, entry: KernelK, locked: KernelK, mid: KernelK, post: KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        entry == (KernelK { cpu_arr: entry.cpu_arr, cpu_op: entry.cpu_op, ctn_mp: entry.ctn_mp, prc_mp: entry.prc_mp, ..snap }),
        entry.ctn_mp.dom() == snap.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger entry.ctn_mp.spec_index(c)] snap.ctn_mp.dom().contains(c) ==> entry.ctn_mp.spec_index(c) == snap.ctn_mp.spec_index(c),
        entry.prc_mp.dom() == snap.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger entry.prc_mp.spec_index(p)] snap.prc_mp.dom().contains(p) ==> entry.prc_mp.spec_index(p) == snap.prc_mp.spec_index(p),
        entry.cpu_op.view().view() == snap.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        entry.cpu_arr.entries_unchanged_except(&snap.cpu_arr, cpu_id),
        entry.cpu_arr.spec_index(cpu_id).view().view().view() == snap.cpu_arr.spec_index(cpu_id).view().view().view(),
        entry.cpu_arr.spec_index(cpu_id).view().being_killed() == snap.cpu_arr.spec_index(cpu_id).view().being_killed(),
        snap.cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        snap.thrd_mp.dom().contains(thrd_ptr),
        snap.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        locked == (KernelK { thrd_mp: locked.thrd_mp, pcid_needflush: locked.pcid_needflush, ..entry }),
        locked.thrd_mp.unchanged_except(&entry.thrd_mp, thrd_ptr),
        locked.thrd_mp.spec_index(thrd_ptr).view() == entry.thrd_mp.spec_index(thrd_ptr).view(),
        locked.thrd_mp.spec_index(thrd_ptr).being_killed() == entry.thrd_mp.spec_index(thrd_ptr).being_killed(),
        thread_exit_running_to_zombie_eof_transition_framing(locked, mid, cpu_id, thrd_ptr),
        post == (KernelK { thrd_mp: post.thrd_mp, pcid_needflush: post.pcid_needflush, cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..mid }),
        post.cpu_op.view().view() == mid.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle),
        post.thrd_mp.unchanged_except(&mid.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == mid.thrd_mp.spec_index(thrd_ptr).view(),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == mid.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.cpu_arr.entries_unchanged_except(&mid.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == mid.cpu_arr.spec_index(cpu_id).view().view().view(),
        post.cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        post.cpu_arr.spec_index(cpu_id).view().being_killed() == mid.cpu_arr.spec_index(cpu_id).view().being_killed(),
    ensures
        post == (KernelK {
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, cpu_trap_frame: post.cpu_trap_frame, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush,
            cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, thrd_mp: post.thrd_mp, ctn_mp: post.ctn_mp, prc_mp: post.prc_mp, cpu_fp: post.cpu_fp, ..snap
        }),
        post.ctn_mp.dom() == snap.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] snap.ctn_mp.dom().contains(c) ==> post.ctn_mp.spec_index(c) == snap.ctn_mp.spec_index(c),
        post.prc_mp.dom() == snap.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] snap.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p) == snap.prc_mp.spec_index(p),
        post.cpu_op.view().view() == snap.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle),
        post.cpu_trap_frame.view().view() == snap.cpu_trap_frame.view().view().remove(cpu_id),
        post.cpu_fp.view().view() == if snap.cpu_arr.spec_index(cpu_id).value.view().view().fp_on { snap.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { snap.cpu_fp.view().view() },
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_arr.spec_index(i) == snap.cpu_arr.spec_index(i),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == snap.cpu_arr.spec_index(cpu_id).value.lock_state_u(),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == snap.cpu_arr.spec_index(cpu_id).value.being_killed(),
        ({
            let a = snap.cpu_arr.spec_index(cpu_id).value.view().view();
            let b = post.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == CpuState::Idle
            &&& b.current_prc is None
            &&& b.current_thrd is None
        }),
        post.thrd_mp.unchanged_except(&snap.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { state: ThreadState::ZOMBIE, trap_frame: post.thrd_mp.spec_index(thrd_ptr).view().trap_frame, ..snap.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).view().trap_frame.view() == Some(snap.cpu_trap_frame.view().view()[cpu_id].value()),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == snap.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == snap.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.cpu_tlb.view() == if locked.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush {
            snap.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { snap.cpu_tlb.view() },
{ reveal(thread_exit_running_to_zombie_eof_transition_framing); }
} // verus!
