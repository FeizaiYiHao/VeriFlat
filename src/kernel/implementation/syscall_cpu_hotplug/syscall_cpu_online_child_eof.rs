use vstd::prelude::*;
use crate::*;

verus! {
/// The online commit: the target cpu turns from Off to Idle, is woken to run Idle, and leaves its cpu set's closed set;
/// nothing else changes.
#[verifier::opaque]
pub(super) open spec fn cpu_online_child_eof_transition_framing(pre: KernelK, post: KernelK, cpu_set_ptr: RwLockCpuSetPtr, target_cpu_id: CpuId, child_ptr: RwLockContainerPtr) -> bool {
    let old_set = pre.cpu_set_mp.spec_index(cpu_set_ptr);
    let new_set = post.cpu_set_mp.spec_index(cpu_set_ptr);
    let old_cpu = pre.cpu_arr.spec_index(target_cpu_id).view();
    let new_cpu = post.cpu_arr.spec_index(target_cpu_id).view();
    &&& post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, cpu_set_mp: post.cpu_set_mp, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(target_cpu_id as int, CpuOpState::Idle)
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(target_cpu_id as int, CpuInterruptState {
        pending: pre.cpu_op.view().interrupts()[target_cpu_id as int].pending.insert(InterruptVector::Wake), ..pre.cpu_op.view().interrupts()[target_cpu_id as int]
    })
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr)
    &&& new_set.is_init() == old_set.is_init()
    &&& new_set.view_rodata() == old_set.view_rodata()
    &&& new_set.view_ghost() == old_set.view_ghost()
    &&& new_set.locking_thread() == old_set.locking_thread()
    &&& new_set.being_killed() == old_set.being_killed()
    &&& new_set.view() == (CpuSet { owned_cpus: new_set.view().owned_cpus, ..old_set.view() })
    &&& new_set.view().owned_cpus.view() == old_set.view().owned_cpus.view()
    &&& new_set.view().owned_cpus.off_view() == old_set.view().owned_cpus.off_view().remove(target_cpu_id)
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, target_cpu_id)
    &&& new_cpu.is_init() == old_cpu.is_init()
    &&& new_cpu.view_rodata() == old_cpu.view_rodata()
    &&& new_cpu.view_ghost() == old_cpu.view_ghost()
    &&& new_cpu.locking_thread() == old_cpu.locking_thread()
    &&& new_cpu.being_killed() == old_cpu.being_killed()
    &&& new_cpu.view().kernel_call_perm() == old_cpu.view().kernel_call_perm()
    &&& new_cpu.view().view() == (CpuView { state: CpuState::Idle, ..old_cpu.view().view() })
}

proof fn cpu_online_child_eof_process_management_inv(pre: KernelK, post: KernelK, cpu_set_ptr: RwLockCpuSetPtr, target_cpu_id: CpuId, child_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        cpu_online_child_eof_transition_framing(pre, post, cpu_set_ptr, target_cpu_id, child_ptr),
        index_valid(NUM_CPUS, target_cpu_id),
        pre.ctn_mp.dom().contains(child_ptr),
        pre.ctn_mp.spec_index(child_ptr).view_rodata().view().cpu_set == cpu_set_ptr,
        pre.cpu_set_mp.dom().contains(cpu_set_ptr),
        pre.cpu_set_mp.spec_index(cpu_set_ptr).view().owned_cpus.off_view().contains(target_cpu_id),
        !pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
        pre.cpu_arr.spec_index(target_cpu_id).view().view().view().state is Off,
        pre.cpu_arr.spec_index(target_cpu_id).view().view().view().owning_ctn == child_ptr,
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(cpu_online_child_eof_transition_framing);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); reveal(cpu_array_wf); reveal(cpu_set_kill_mark_wf); };
}

/// Closes every kernel invariant after the online commit from the entry invariants, the summary, and the
/// representation facts its callees guarantee.
pub(super) proof fn cpu_online_child_eof(pre: KernelK, post: KernelK, cpu_set_ptr: RwLockCpuSetPtr, target_cpu_id: CpuId, child_ptr: RwLockContainerPtr)
    requires
        cpu_present(target_cpu_id),
        pre.inv(),
        cpu_online_child_eof_transition_framing(pre, post, cpu_set_ptr, target_cpu_id, child_ptr),
        index_valid(NUM_CPUS, target_cpu_id),
        pre.ctn_mp.dom().contains(child_ptr),
        pre.ctn_mp.spec_index(child_ptr).view_rodata().view().cpu_set == cpu_set_ptr,
        pre.cpu_set_mp.dom().contains(cpu_set_ptr),
        pre.cpu_set_mp.spec_index(cpu_set_ptr).view().owned_cpus.off_view().contains(target_cpu_id),
        !pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
        pre.cpu_arr.spec_index(target_cpu_id).view().view().view().state is Off,
        pre.cpu_arr.spec_index(target_cpu_id).view().view().view().owning_ctn == child_ptr,
        pre.cpu_op.view().view()[target_cpu_id as int] is Off,
        post.cpu_arr.inv(),
        post.cpu_arr.spec_index(target_cpu_id).view().view().wf(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view().owned_cpus.wf(),
    ensures post.inv(),
{
    reveal(cpu_online_child_eof_transition_framing);
    assert(post.subsystems_inv()) by { reveal(cpu_array_wf); reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_set_objects_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf); };
    assert(post.memory_management_inv()) by { reveal(cpu_set_pages_wf); };
    cpu_online_child_eof_process_management_inv(pre, post, cpu_set_ptr, target_cpu_id, child_ptr);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), target_cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != target_cpu_id implies {
        &&& post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int]
        &&& post.cpu_op.view().interrupts()[c as int] == pre.cpu_op.view().interrupts()[c as int]
        &&& post.cpu_op.view().halt_decided()[c as int] == pre.cpu_op.view().halt_decided()[c as int]
    } by {}
    assert(post.cpu_op.view().interrupts()[target_cpu_id as int].pending.contains(InterruptVector::Wake));
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), target_cpu_id);
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(cpu_online_child_eof_transition_framing); no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post); };
}
}
