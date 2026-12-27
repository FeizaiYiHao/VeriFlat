use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_cpu_spec::new_container_cpu_transfer_eof_transition_framing;

verus! {
/// The CPU transfer keeps every subsystem invariant: only the moved CPU's owner and lock and the two CPU sets' members change.
proof fn new_container_cpu_transfer_eof_subsystems_inv(pre: KernelK, post: KernelK, parent_container: RwLockContainerPtr, child_container: RwLockContainerPtr, parent_cpu_set: RwLockCpuSetPtr, child_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, thread_id: LockThreadId)
    requires
        pre.inv(),
        new_container_cpu_transfer_eof_transition_framing(pre, post, parent_container, child_container, parent_cpu_set, child_cpu_set, transfer_cpu_id, thread_id),
        index_valid(NUM_CPUS, transfer_cpu_id),
        parent_cpu_set != child_cpu_set,
        pre.cpu_set_mp.dom().contains(parent_cpu_set),
        pre.cpu_set_mp.dom().contains(child_cpu_set),
        pre.cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
        !pre.cpu_set_mp.spec_index(child_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id),
        !pre.cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(child_cpu_set).being_killed(),
        pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off,
        post.cpu_arr.inv(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.wf(),
        post.cpu_set_mp.spec_index(child_cpu_set).view().owned_cpus.wf(),
    ensures
        post.subsystems_inv(),
{
    reveal(new_container_cpu_transfer_eof_transition_framing);
    assert(post.subsystems_inv()) by { reveal(cpu_set_objects_wf); reveal(cpu_array_wf); reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(default_pagetable_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf); };
}

pub(super) proof fn new_container_cpu_transfer_eof(pre: KernelK, post: KernelK, parent_container: RwLockContainerPtr, child_container: RwLockContainerPtr, parent_cpu_set: RwLockCpuSetPtr, child_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, thread_id: LockThreadId)
    requires
        pre.inv(),
        new_container_cpu_transfer_eof_transition_framing(pre, post, parent_container, child_container, parent_cpu_set, child_cpu_set, transfer_cpu_id, thread_id),
        index_valid(NUM_CPUS, transfer_cpu_id),
        parent_cpu_set != child_cpu_set,
        pre.ctn_mp.dom().contains(parent_container),
        pre.ctn_mp.dom().contains(child_container),
        pre.cpu_set_mp.dom().contains(parent_cpu_set),
        pre.cpu_set_mp.dom().contains(child_cpu_set),
        pre.ctn_mp.spec_index(parent_container).view_rodata().view().cpu_set == parent_cpu_set,
        pre.ctn_mp.spec_index(child_container).view_rodata().view().cpu_set == child_cpu_set,
        pre.cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
        !pre.cpu_set_mp.spec_index(child_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id),
        !pre.cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(child_cpu_set).being_killed(),
        pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off,
        pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == parent_container,
        post.cpu_arr.inv(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.wf(),
        post.cpu_set_mp.spec_index(child_cpu_set).view().owned_cpus.wf(),
        thread_id != transfer_cpu_id,
    ensures
        post.inv(),
{
    reveal(new_container_cpu_transfer_eof_transition_framing);
    new_container_cpu_transfer_eof_subsystems_inv(pre, post, parent_container, child_container, parent_cpu_set, child_cpu_set, transfer_cpu_id, thread_id);
    assert(post.memory_management_inv()) by { assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); }; };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { reveal(thread_cpu_wf); };
    };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(new_container_cpu_transfer_eof_transition_framing); cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, transfer_cpu_id); cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()); no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
}
}
