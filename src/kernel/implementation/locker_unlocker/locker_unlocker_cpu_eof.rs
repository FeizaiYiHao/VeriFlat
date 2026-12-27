use vstd::prelude::*;
use crate::*;

verus! {
/// Closes `inv()` after `wlock_own_cpu`, `wlock_cpu`, or `wlock_off_cpu`: only the target slot's lock state and holder
/// moved, and when the own cpu `entered` its kernel step, its kernel-call permission left the cpu object and its running
/// state became InStep.
pub(super) proof fn wlock_cpu_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, holder: CpuId, entered: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..pre }),
        post.cpu_arr.inv(),
        post.cpu_arr.view().len() == pre.cpu_arr.view().len(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        entered ==> holder == cpu_id,
        post.cpu_op.view().view() == if entered { pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep) } else { pre.cpu_op.view().view() },
        post.cpu_op.view().store_buffers() == if entered { pre.cpu_op.view().store_buffers().insert(cpu_id, Set::<PendingStore>::empty()) } else { pre.cpu_op.view().store_buffers() },
        post.cpu_op.view().interrupts() == if entered {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: false, halted: false, ..pre.cpu_op.view().interrupts()[cpu_id as int] })
        } else { pre.cpu_op.view().interrupts() },
        post.cpu_op.view().halt_decided() == if entered { pre.cpu_op.view().halt_decided().update(cpu_id as int, false) } else { pre.cpu_op.view().halt_decided() },
        entered ==> cpu_present(cpu_id),
        ({
            let pre_lock = pre.cpu_arr.spec_index(cpu_id).view();
            let post_lock = post.cpu_arr.spec_index(cpu_id).view();
            &&& !pre_lock.locked()
            &&& post_lock.wlocked()
            &&& post_lock.inv()
            &&& post_lock.view().view() == pre_lock.view().view()
            &&& post_lock.view().kernel_call_perm() == if entered { None } else { pre_lock.view().kernel_call_perm() }
            &&& post_lock.view_rodata() == pre_lock.view_rodata()
            &&& post_lock.view_ghost() == Some(holder)
            &&& post_lock.being_killed() == pre_lock.being_killed()
            &&& post_lock.killer_info() == pre_lock.killer_info()
            &&& post_lock.control() == pre_lock.control()
        }),
        post.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) ==> !(pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn)
            && pre.ctn_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).wlocked_by_thread(cpu_id)),
    ensures
        post.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].view() == (post.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
{
    wlock_cpu_eof_subsystems(pre, post, cpu_id, holder, entered);
    wlock_cpu_eof_process_and_tlb(pre, post, cpu_id, holder, entered);
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert(cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()));
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

/// Part of `wlock_cpu_eof`: the cpu subsystem, its hardware cr3/pcid word and the store buffers.
pub(super) proof fn wlock_cpu_eof_subsystems(pre: KernelK, post: KernelK, cpu_id: CpuId, holder: CpuId, entered: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..pre }),
        post.cpu_arr.inv(),
        post.cpu_arr.view().len() == pre.cpu_arr.view().len(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        entered ==> holder == cpu_id,
        post.cpu_op.view().view() == if entered { pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep) } else { pre.cpu_op.view().view() },
        post.cpu_op.view().store_buffers() == if entered { pre.cpu_op.view().store_buffers().insert(cpu_id, Set::<PendingStore>::empty()) } else { pre.cpu_op.view().store_buffers() },
        post.cpu_op.view().interrupts() == if entered {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: false, halted: false, ..pre.cpu_op.view().interrupts()[cpu_id as int] })
        } else { pre.cpu_op.view().interrupts() },
        post.cpu_op.view().halt_decided() == if entered { pre.cpu_op.view().halt_decided().update(cpu_id as int, false) } else { pre.cpu_op.view().halt_decided() },
        entered ==> cpu_present(cpu_id),
        ({
            let pre_lock = pre.cpu_arr.spec_index(cpu_id).view();
            let post_lock = post.cpu_arr.spec_index(cpu_id).view();
            &&& !pre_lock.locked()
            &&& post_lock.wlocked()
            &&& post_lock.inv()
            &&& post_lock.view().view() == pre_lock.view().view()
            &&& post_lock.view().kernel_call_perm() == if entered { None } else { pre_lock.view().kernel_call_perm() }
            &&& post_lock.view_rodata() == pre_lock.view_rodata()
            &&& post_lock.view_ghost() == Some(holder)
            &&& post_lock.being_killed() == pre_lock.being_killed()
            &&& post_lock.killer_info() == pre_lock.killer_info()
            &&& post_lock.control() == pre_lock.control()
        }),
    ensures
        post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == (post.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        cpu_array_wf(post.cpu_arr, post.dflt_pt.view()),
        post.subsystems_inv(),
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    assert(post.cpu_hw_cr3_pcid[cpu_id as int].view() == (post.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by { reveal(cpu_hw_cr3_pcid_wf); };
    assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
    assert(post.subsystems_inv()) by { reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    if entered {
        assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies {
            &&& post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int]
            &&& post.cpu_op.view().interrupts()[c as int] == pre.cpu_op.view().interrupts()[c as int]
            &&& post.cpu_op.view().halt_decided()[c as int] == pre.cpu_op.view().halt_decided()[c as int]
        } by {}
        assert(post.cpu_op.view().view()[cpu_id as int] is InStep);
        assert(!post.cpu_op.view().interrupts()[cpu_id as int].interrupt_flag && !post.cpu_op.view().interrupts()[cpu_id as int].halted);
        assert(!post.cpu_op.view().halt_decided()[cpu_id as int]);
        other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id);
    } else {
        cpu_op_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view());
    }
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
}

/// Part of `wlock_cpu_eof`: the process-management invariants and the cpu TLB and structure caches.
pub(super) proof fn wlock_cpu_eof_process_and_tlb(pre: KernelK, post: KernelK, cpu_id: CpuId, holder: CpuId, entered: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..pre }),
        post.cpu_arr.inv(),
        post.cpu_arr.view().len() == pre.cpu_arr.view().len(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        entered ==> holder == cpu_id,
        post.cpu_op.view().view() == if entered { pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep) } else { pre.cpu_op.view().view() },
        post.cpu_op.view().store_buffers() == if entered { pre.cpu_op.view().store_buffers().insert(cpu_id, Set::<PendingStore>::empty()) } else { pre.cpu_op.view().store_buffers() },
        post.cpu_op.view().interrupts() == if entered {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: false, halted: false, ..pre.cpu_op.view().interrupts()[cpu_id as int] })
        } else { pre.cpu_op.view().interrupts() },
        post.cpu_op.view().halt_decided() == if entered { pre.cpu_op.view().halt_decided().update(cpu_id as int, false) } else { pre.cpu_op.view().halt_decided() },
        entered ==> cpu_present(cpu_id),
        ({
            let pre_lock = pre.cpu_arr.spec_index(cpu_id).view();
            let post_lock = post.cpu_arr.spec_index(cpu_id).view();
            &&& !pre_lock.locked()
            &&& post_lock.wlocked()
            &&& post_lock.inv()
            &&& post_lock.view().view() == pre_lock.view().view()
            &&& post_lock.view().kernel_call_perm() == if entered { None } else { pre_lock.view().kernel_call_perm() }
            &&& post_lock.view_rodata() == pre_lock.view_rodata()
            &&& post_lock.view_ghost() == Some(holder)
            &&& post_lock.being_killed() == pre_lock.being_killed()
            &&& post_lock.killer_info() == pre_lock.killer_info()
            &&& post_lock.control() == pre_lock.control()
        }),
        post.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) ==> !(pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn)
            && pre.ctn_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).wlocked_by_thread(cpu_id)),
    ensures
        post.process_management_inv(),
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by { reveal(cpu_own_container_write_owner_wf); };
    assert(post.process_management_inv()) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
}

/// Closes `inv()` after `wunlock_cpu`: the released remote slot was outside a kernel step, and its hardware cr3/pcid
/// word matches its view.
pub(super) proof fn wunlock_cpu_eof(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        !(pre.cpu_op.view().view()[cpu_id as int] is InStep),
        pre.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        post == (KernelK { cpu_arr: post.cpu_arr, ..pre }),
        post.cpu_arr.inv(),
        post.cpu_arr.view().len() == pre.cpu_arr.view().len(),
        post.cpu_arr.unchanged_except(&pre.cpu_arr, cpu_id),
        ({
            let pre_lock = pre.cpu_arr.spec_index(cpu_id).view();
            let post_lock = post.cpu_arr.spec_index(cpu_id).view();
            &&& post_lock.locking_thread() == RwLockState::None
            &&& post_lock.inv()
            &&& post_lock.view() == pre_lock.view()
            &&& post_lock.view_rodata() == pre_lock.view_rodata()
            &&& post_lock.view_ghost() is None
            &&& post_lock.control() == pre_lock.control()
        }),
    ensures
        post.inv(),
{
    assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
    assert(post.subsystems_inv()) by { reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf); };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view());
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

/// Closes `inv()` after `wunlock_own_cpu` or `wunlock_own_cpu_for_halt`: the own cpu left its kernel step, so its
/// running state is the resting state of its scheduling state, its interrupt flag is set unless `for_halt` (only an
/// Idle or Off cpu leaves it clear, and decides to halt), its kernel-call permission is back in its released cpu object, and
/// its hardware cr3/pcid word matches its view.
pub(super) proof fn wunlock_own_cpu_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, for_halt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        for_halt ==> !(pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running),
        for_halt && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Idle ==> own_shard_empty_and_no_offline_request(pre.cpu_arr, pre.sched_mp, pre.cpu_offline_mp, cpu_id),
        post.cpu_op.view().interrupts() == if for_halt { pre.cpu_op.view().interrupts() } else {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: true, ..pre.cpu_op.view().interrupts()[cpu_id as int] })
        },
        post.cpu_op.view().halt_decided() == if for_halt { pre.cpu_op.view().halt_decided().update(cpu_id as int, true) } else { pre.cpu_op.view().halt_decided() },
        pre.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).view().view().view().state)),
        post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers(),
        post.cpu_arr.inv(),
        post.cpu_arr.view().len() == pre.cpu_arr.view().len(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        ({
            let pre_lock = pre.cpu_arr.spec_index(cpu_id).view();
            let post_lock = post.cpu_arr.spec_index(cpu_id).view();
            &&& post_lock.locking_thread() == RwLockState::None
            &&& post_lock.inv()
            &&& post_lock.view().view() == pre_lock.view().view()
            &&& post_lock.view().kernel_call_perm() == Some(cpu_id)
            &&& post_lock.view_rodata() == pre_lock.view_rodata()
            &&& post_lock.view_ghost() is None
            &&& post_lock.control() == pre_lock.control()
        }),
    ensures
        post.inv(),
{
    assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
    assert(post.subsystems_inv()) by { reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf); };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies {
        &&& post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int]
        &&& post.cpu_op.view().interrupts()[c as int] == pre.cpu_op.view().interrupts()[c as int]
        &&& post.cpu_op.view().halt_decided()[c as int] == pre.cpu_op.view().halt_decided()[c as int]
    } by {}
    assert(!post.cpu_op.view().interrupts()[cpu_id as int].halted);
    assert(post.cpu_op.view().halt_decided()[cpu_id as int] == for_halt);
    assert(post.cpu_op.view().interrupts()[cpu_id as int].interrupt_flag == !for_halt);
    assert(for_halt ==> post.cpu_op.view().view()[cpu_id as int] is Idle || post.cpu_op.view().view()[cpu_id as int] is Off);
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id);
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    own_cpu_step_exit_implies_halting_invariants(pre, post, cpu_id, for_halt);
}
} // verus!
