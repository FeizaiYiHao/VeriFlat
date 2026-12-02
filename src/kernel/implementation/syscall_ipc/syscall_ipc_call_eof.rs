use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_spec::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

verus! {
/// The cpu and emptied-thread relations close after the transition.
proof fn ipc_call_handoff_eof_cpu_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.subsystems_inv(),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_call_handoff_eof_transition_framing);
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); reveal(container_thread_wf); reveal(container_process_wf); reveal(process_thread_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); reveal(process_pagetable_wf); reveal(process_thread_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { reveal(thread_cpu_wf); };
}

/// The endpoint queue, descriptor, and reference-counter relations close after the transition.
proof fn ipc_call_handoff_eof_endpoint_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.subsystems_inv(),
    ensures
        thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp),
        container_endpoint_wf(post.ctn_mp, post.ep_mp),
{
    reveal(ipc_call_handoff_eof_transition_framing);
    assert(thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_ref_counter_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { seq_skip_one_implies_contains_and_index_shift::<RwLockThreadPtr>(); reveal(endpoint_perms_wf); reveal(LinkedList::wf_value_list); reveal(LinkedList::value_list_unique); reveal(thread_endpoint_queue_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(thread_endpoint_ref_counter_wf); container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
}

/// The caller and callee link to each other after the handoff.
proof fn ipc_call_handoff_eof_caller_callee_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.subsystems_inv(),
    ensures thread_caller_callee_wf(post.thrd_mp),
{
    reveal(ipc_call_handoff_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
}

proof fn ipc_call_handoff_eof_process_management_inv(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(ipc_call_handoff_eof_transition_framing);
    ipc_call_handoff_eof_cpu_wf(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    ipc_call_handoff_eof_endpoint_wf(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    ipc_call_handoff_eof_caller_callee_wf(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    assert(post.process_management_inv()) by {
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); reveal(container_scheduler_wf); reveal(container_thread_wf); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
            thread_dangling_chain_end_on_caller_chain(pre.thrd_mp, callee_ptr, Set::<RwLockThreadPtr>::empty(), pre.thrd_mp.spec_index(callee_ptr).view().call_depth.view());
            reveal(thread_dangling_chain_end_wf); reveal(thread_caller_callee_wf);
        };
    };
}

/// The thread permission relations close after the call handoff.
proof fn ipc_call_handoff_eof_thread_perms_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
    ensures thread_perms_wf(post.thrd_mp),
{
    hide(Seq::contains);
    reveal(ipc_call_handoff_eof_transition_framing);
    assert(thread_perms_wf(post.thrd_mp)) by {
        reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
}

/// Closes every invariant after the call handoff from the entry invariants, the summary, and the
/// representation facts produced by the switch and the dequeue.
pub(super) proof fn ipc_call_handoff_eof_subsystems(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.subsystems_inv(),
{
    hide(Seq::contains);
    reveal(ipc_call_handoff_eof_transition_framing);
    ipc_call_handoff_eof_thread_perms_wf(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        assert(pcid_needflush_wf(post.pcid_needflush)) by { reveal(pcid_needflush_wf); };
        assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by {
            reveal(process_thread_wf); reveal(process_pagetable_wf); reveal(pagetable_perms_wf); reveal(PageTableHigher::table_pages_wf); reveal(cpu_hw_cr3_pcid_wf);
        };
        assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
        assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
        assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); thread_perms_wf_implies_node_slot_addrs(pre.thrd_mp, callee_ptr); };
        reveal(KernelK::default_pagetable_wf);
    };
}

pub(super) proof fn ipc_call_handoff_eof_memory(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
    ensures
        post.memory_management_inv(),
{
    hide(Seq::contains);
    reveal(ipc_call_handoff_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
}

pub(super) proof fn ipc_call_handoff_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(caller_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().state is RECEIVING_CALL,
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == callee_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(caller_ptr),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
    ensures post.inv(),
{
    reveal(ipc_call_handoff_eof_transition_framing);
    ipc_call_handoff_eof_subsystems(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    ipc_call_handoff_eof_memory(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    ipc_call_handoff_eof_process_management_inv(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_proc_pcid_match); reveal(cpu_dirty_map_pagetable_pcid_match); reveal(cpu_dirty_map_covers_nonempty_tlb);
        reveal(process_pagetable_wf); reveal(container_process_wf); reveal(process_thread_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(callee_ptr).view().owning_proc); };
    assert(structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        reveal(structure_cache_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(callee_ptr).view().owning_proc);
    };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id);
    };
}

/// The handoff changes the actor's CPU, the actor-held participants and channel, and its destination PCID.
pub(super) proof fn ipc_call_handoff_eof_holdings(
    pre: KernelK, post: KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, actor: LockThreadId,
)
    requires
        pre.inv(),
        post.inv(),
        cpu_id == actor,
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(actor),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(actor),
        pre.thrd_mp.spec_index(callee_ptr).wlocked_by_thread(actor),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ep_mp.spec_index(ep_ptr).wlocked_by_thread(actor),
        ({
            let next_process = pre.thrd_mp.spec_index(callee_ptr).view().owning_proc;
            let target = pre.prc_mp.spec_index(next_process).view_rodata().view();
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pcid_valid(target.pcid)
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process != Some(next_process)
                ==> pre.pcid_needflush.spec_index(cpu_id, target.pcid).wlocked_by_thread(actor)
        }),
        ipc_call_handoff_eof_transition_framing(pre, post, cpu_id, caller_ptr, ep_ptr, callee_ptr, in_interrupt),
    ensures crate::kernel::other_threads_holdings_kept(pre, post, actor),
{
    crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
    reveal(ipc_call_handoff_eof_transition_framing); reveal(crate::kernel::other_threads_holdings_kept);
}

/// The cpu and emptied-thread relations close after the acceptance.
proof fn ipc_accept_call_eof_cpu_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        post.subsystems_inv(),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_accept_call_eof_transition_framing);
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_thread_wf); reveal(process_thread_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
}

/// The endpoint queue, descriptor, and reference-counter relations close after the acceptance.
proof fn ipc_accept_call_eof_endpoint_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        post.subsystems_inv(),
    ensures
        thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp),
        container_endpoint_wf(post.ctn_mp, post.ep_mp),
{
    reveal(ipc_accept_call_eof_transition_framing);
    assert(thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_ref_counter_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { seq_skip_one_implies_contains_and_index_shift::<RwLockThreadPtr>(); reveal(endpoint_perms_wf); reveal(LinkedList::wf_value_list); reveal(LinkedList::value_list_unique); reveal(thread_endpoint_queue_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(thread_endpoint_ref_counter_wf); container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
}

/// The accepted caller and the callee link to each other.
proof fn ipc_accept_call_eof_caller_callee_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        post.subsystems_inv(),
    ensures thread_caller_callee_wf(post.thrd_mp),
{
    reveal(ipc_accept_call_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
}

/// The dangling-chain relation closes after the caller is linked to the callee.
proof fn ipc_accept_call_eof_dangling_chain_end_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        post.subsystems_inv(),
        thread_caller_callee_wf(post.thrd_mp),
    ensures thread_dangling_chain_end_wf(post.thrd_mp),
{
    reveal(ipc_accept_call_eof_transition_framing);
    assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
        thread_dangling_chain_end_on_caller_chain(pre.thrd_mp, callee_ptr, Set::<RwLockThreadPtr>::empty(), pre.thrd_mp.spec_index(callee_ptr).view().call_depth.view());
        reveal(thread_dangling_chain_end_wf); reveal(thread_caller_callee_wf);
    };
}

proof fn ipc_accept_call_eof_process_management_inv(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(ipc_accept_call_eof_transition_framing);
    ipc_accept_call_eof_cpu_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_accept_call_eof_endpoint_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_accept_call_eof_caller_callee_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_accept_call_eof_dangling_chain_end_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); reveal(container_thread_wf); };
    };
}

/// The thread permission relations close after the call acceptance.
proof fn ipc_accept_call_eof_thread_perms_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        endpoint_perms_wf(post.ep_mp),
    ensures thread_perms_wf(post.thrd_mp),
{
    reveal(ipc_accept_call_eof_transition_framing);
    assert(thread_perms_wf(post.thrd_mp)) by {
        reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
}

/// Closes every invariant after the call acceptance from the entry invariants, the summary, and the
/// representation facts produced by the dequeue.
pub(super) proof fn ipc_accept_call_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr, actor: LockThreadId)
    requires
        pre.inv(),
        pre.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(actor),
        pre.thrd_mp.spec_index(callee_ptr).wlocked_by_thread(actor),
        pre.ep_mp.spec_index(ep_ptr).wlocked_by_thread(actor),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        !pre.thrd_mp.spec_index(callee_ptr).being_killed(),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller is None,
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(callee_ptr).locking_thread()->Write_thread_id) ==> u == caller_ptr || u == callee_ptr,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is CALLING,
        pre.thrd_mp.spec_index(caller_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().blocking_endpoint_ptr == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(callee_ptr).view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() > 0,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view()[0] == caller_ptr,
        pre.ep_mp.spec_index(ep_ptr).view().queue_state is SEND,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        ipc_accept_call_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.inv(),
        other_threads_holdings_kept(pre, post, actor),
{
    reveal(ipc_accept_call_eof_transition_framing);
    ipc_accept_call_eof_thread_perms_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(post.subsystems_inv()) by { reveal(cpu_array_wf); reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(KernelK::default_pagetable_wf); };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    ipc_accept_call_eof_process_management_inv(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(post.inv()) by { reveal(cpu_array_wf); reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_tlb); reveal(cpu_dirty_map_proc_pcid_match); reveal(cpu_dirty_map_pagetable_pcid_match); reveal(cpu_tlb_wf); };
    assert(other_threads_holdings_kept(pre, post, actor)) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
        reveal(other_threads_holdings_kept);
    };
}

/// The reply handoff leaves the cpu and emptied-thread relations closed.
proof fn ipc_reply_handoff_eof_cpu_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.subsystems_inv(),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); reveal(container_thread_wf); reveal(container_process_wf); reveal(process_thread_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); reveal(process_pagetable_wf); reveal(process_thread_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { reveal(thread_cpu_wf); };
}

/// The reply handoff leaves the caller and callee links closed.
proof fn ipc_reply_handoff_eof_caller_callee_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.subsystems_inv(),
    ensures thread_caller_callee_wf(post.thrd_mp),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
}

/// The reply handoff leaves the endpoint queue, descriptor, and reference-counter relations closed.
proof fn ipc_reply_handoff_eof_endpoint_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.subsystems_inv(),
    ensures
        thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp),
        container_endpoint_wf(post.ctn_mp, post.ep_mp),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    assert(thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_ref_counter_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { seq_push_implies_contains::<RwLockThreadPtr>(); reveal(endpoint_perms_wf); reveal(LinkedList::wf_value_list); reveal(thread_endpoint_queue_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(thread_endpoint_ref_counter_wf); container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
}

proof fn ipc_reply_handoff_eof_process_management_inv(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    ipc_reply_handoff_eof_cpu_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_reply_handoff_eof_caller_callee_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_reply_handoff_eof_endpoint_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(post.process_management_inv()) by {
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by { thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp); };
    };
}

/// The thread permission relations close after the reply handoff.
proof fn ipc_reply_handoff_eof_thread_perms_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
    ensures thread_perms_wf(post.thrd_mp),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    assert(thread_perms_wf(post.thrd_mp)) by {
        reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
}

/// Closes every invariant after the reply handoff from the entry invariants, the summary, and the
/// representation facts produced by the switch and the enqueue.
pub(super) proof fn ipc_reply_handoff_eof_subsystems(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.subsystems_inv(),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    ipc_reply_handoff_eof_thread_perms_wf(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        assert(pcid_needflush_wf(post.pcid_needflush)) by { reveal(pcid_needflush_wf); };
        assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by {
            reveal(process_thread_wf); reveal(process_pagetable_wf); reveal(pagetable_perms_wf); reveal(PageTableHigher::table_pages_wf); reveal(cpu_hw_cr3_pcid_wf);
        };
        assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
        assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
        assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); thread_perms_wf_implies_node_slot_addrs(pre.thrd_mp, caller_ptr); };
        reveal(KernelK::default_pagetable_wf);
    };
}

pub(super) proof fn ipc_reply_handoff_eof_memory(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
    ensures
        post.memory_management_inv(),
{
    hide(Seq::contains);
    reveal(ipc_reply_handoff_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
}

pub(super) proof fn ipc_reply_handoff_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, caller_ptr: RwLockThreadPtr, actor: LockThreadId)
    requires
        pre.inv(),
        actor == cpu_id,
        pre.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(actor),
        pre.thrd_mp.spec_index(callee_ptr).wlocked_by_thread(actor),
        pre.ep_mp.spec_index(ep_ptr).wlocked_by_thread(actor),
        cpu_and_page_slots_kept(pre, post, actor),
        index_valid(NUM_CPUS, cpu_id),
        caller_ptr != callee_ptr,
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.dom().contains(callee_ptr),
        pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        pre.ep_mp.dom().contains(ep_ptr),
        pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        pcid_valid(pre.prc_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc),
        pre.thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(callee_ptr).view().callee is None,
        pre.thrd_mp.spec_index(callee_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
        pre.ep_mp.spec_index(ep_ptr).view().queue.view().len() == 0 || pre.ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
        !pre.ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
        !pre.ep_mp.spec_index(ep_ptr).view().queue.map().dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().endpoint_linkedlist_node.addr()),
        ipc_reply_handoff_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_bitmap.inv(),
        endpoint_perms_wf(post.ep_mp),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
    ensures post.inv(), other_threads_holdings_kept(pre, post, actor),
{
    reveal(ipc_reply_handoff_eof_transition_framing);
    ipc_reply_handoff_eof_subsystems(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_reply_handoff_eof_memory(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    ipc_reply_handoff_eof_process_management_inv(pre, post, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_proc_pcid_match); reveal(cpu_dirty_map_pagetable_pcid_match); reveal(cpu_dirty_map_covers_nonempty_tlb);
        reveal(process_pagetable_wf); reveal(container_process_wf); reveal(process_thread_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(caller_ptr).view().owning_proc); };
    assert(structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        reveal(structure_cache_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(caller_ptr).view().owning_proc);
    };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id);
    };
    assert(other_threads_holdings_kept(pre, post, actor)) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
        reveal(other_threads_holdings_kept);
        assert(process_objects_kept(pre, post, actor)) by {
            thread_perms_wf_implies_map_perms_wf(pre.thrd_mp);
            thread_perms_wf_implies_map_perms_wf(post.thrd_mp);
            endpoint_perms_wf_implies_map_perms_wf(pre.ep_mp);
            endpoint_perms_wf_implies_map_perms_wf(post.ep_mp);
        };
    };
}
pub(super) proof fn ipc_accept_call_unlock_eof_implies_other_threads_holdings_kept(
    pre: KernelK, post: KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, caller_ptr: RwLockThreadPtr, actor: LockThreadId,
)
    requires
        pre.inv(),
        post.inv(),
        cpu_id == actor,
        ipc_accept_call_unlock_eof_transition_framing(pre, post, cpu_id, callee_ptr, ep_ptr, caller_ptr, actor),
    ensures
        other_threads_holdings_kept(pre, post, actor),
{
    reveal(ipc_accept_call_unlock_eof_transition_framing);
    kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
    assert(process_objects_kept(pre, post, actor)) by {
        reveal(other_threads_holdings_kept);
        thread_perms_wf_implies_map_perms_wf(pre.thrd_mp);
        thread_perms_wf_implies_map_perms_wf(post.thrd_mp);
        endpoint_perms_wf_implies_map_perms_wf(pre.ep_mp);
        endpoint_perms_wf_implies_map_perms_wf(post.ep_mp);
    };
    assert(cpu_and_page_slots_kept(pre, post, actor)) by {
        reveal(other_threads_holdings_kept);
        cpu_array_wf_implies_array_inv(pre.cpu_arr, pre.dflt_pt.view());
        cpu_array_wf_implies_array_inv(post.cpu_arr, post.dflt_pt.view());
    };
    reveal(other_threads_holdings_kept);
}

}
