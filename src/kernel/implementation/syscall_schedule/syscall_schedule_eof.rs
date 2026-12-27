use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_schedule_spec::scheduler_context_switch_eof_transition_framing;

verus! {
proof fn scheduler_context_switch_eof_container_thread_scheduler(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pre.ctn_mp.dom().contains(old_cpu.owning_ctn)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == old_cpu.owning_ctn
            &&& pre.thrd_mp.spec_index(next_thread).view().owning_ctn == old_cpu.owning_ctn
            &&& pre.ctn_mp.spec_index(old_cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        post.subsystems_inv(),
    ensures thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
{
    reveal(scheduler_context_switch_eof_transition_framing);
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
        let cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
        assert(cpu.current_thrd is Some ==> pre.thrd_mp.spec_index(cpu.current_thrd.unwrap()).view().owning_ctn == cpu.owning_ctn) by {
            cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(pre.thrd_mp, pre.cpu_arr, cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
            if cpu.current_thrd is Some { process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, cpu.current_thrd.unwrap()); }
        };
        assert(pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().no_duplicates()) by { scheduler_objects_wf_at(pre.sched_mp, sched_ptr); reveal(LinkedList::value_list_unique); reveal(LinkedList::wf_value_list); };
        reveal(thread_scheduler_wf); reveal(container_scheduler_wf);
        seq_push_implies_contains::<RwLockThreadPtr>(); seq_skip_one_implies_contains_and_index_shift::<RwLockThreadPtr>();
    };
}

/// The cpu relations close after the switch.
proof fn scheduler_context_switch_eof_cpu_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pre.ctn_mp.dom().contains(old_cpu.owning_ctn)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == old_cpu.owning_ctn
            &&& pre.thrd_mp.spec_index(next_thread).view().owning_ctn == old_cpu.owning_ctn
            &&& pre.ctn_mp.spec_index(old_cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        post.subsystems_inv(),
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(scheduler_context_switch_eof_transition_framing);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(container_thread_wf); reveal(container_process_wf); reveal(process_thread_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); reveal(process_pagetable_wf); reveal(process_objects_wf); reveal(process_thread_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { reveal(thread_cpu_wf); };
}

/// The endpoint, call-link, and dangling-chain relations close after the switch.
proof fn scheduler_context_switch_eof_endpoint_wf(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pre.ctn_mp.dom().contains(old_cpu.owning_ctn)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == old_cpu.owning_ctn
            &&& pre.thrd_mp.spec_index(next_thread).view().owning_ctn == old_cpu.owning_ctn
            &&& pre.ctn_mp.spec_index(old_cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        post.subsystems_inv(),
    ensures
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        thread_caller_callee_wf(post.thrd_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
{
    reveal(scheduler_context_switch_eof_transition_framing);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

proof fn scheduler_context_switch_eof_process_management_inv(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pre.ctn_mp.dom().contains(old_cpu.owning_ctn)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == old_cpu.owning_ctn
            &&& pre.thrd_mp.spec_index(next_thread).view().owning_ctn == old_cpu.owning_ctn
            &&& pre.ctn_mp.spec_index(old_cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(scheduler_context_switch_eof_transition_framing);
    scheduler_context_switch_eof_container_thread_scheduler(pre, post, cpu_id, sched_ptr, next_thread);
    scheduler_context_switch_eof_cpu_wf(pre, post, cpu_id, sched_ptr, next_thread);
    scheduler_context_switch_eof_endpoint_wf(pre, post, cpu_id, sched_ptr, next_thread);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    };
}

pub(super) proof fn scheduler_context_switch_eof_subsystems(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pcid_valid(pre.prc_mp.spec_index(next_process).view_rodata().view().pcid)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& pre.thrd_mp.spec_index(prev).view().syscall_progress.view() is None
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(sched_ptr).shards.inv(),
        post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
    ensures
        post.subsystems_inv(),
{
    hide(Seq::contains);
    reveal(scheduler_context_switch_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
        assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); thread_objects_wf_implies_node_slot_addrs(pre.thrd_mp, next_thread); };
        assert(cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr)) by { reveal(cpu_fp_wf); thread_objects_wf_at(pre.thrd_mp, next_thread); };
        scheduler_context_switch_eof_thread_perms(pre, post, cpu_id, sched_ptr, next_thread);
        assert(scheduler_objects_wf(post.sched_mp)) by { reveal(scheduler_objects_wf); };
        assert(pcid_needflush_wf(post.pcid_needflush)) by { reveal(pcid_needflush_wf); };
        scheduler_context_switch_eof_cpu_hw_cr3_pcid(pre, post, cpu_id, sched_ptr, next_thread);
        assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { cpu_offline_flags_wf_preserved_for_cpu_owner_eq(post.cpu_offline_mp, pre.cpu_arr, post.cpu_arr); };
    };
}

/// Thread-map leaf of `scheduler_context_switch_eof_subsystems`, kept apart from the process and page-table reveals.
proof fn scheduler_context_switch_eof_thread_perms(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pcid_valid(pre.prc_mp.spec_index(next_process).view_rodata().view().pcid)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& pre.thrd_mp.spec_index(prev).view().syscall_progress.view() is None
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(sched_ptr).shards.inv(),
        post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
    ensures
        thread_objects_wf(post.thrd_mp),
{
    hide(Seq::contains);
    reveal(scheduler_context_switch_eof_transition_framing);
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked);
    reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    cpu_fp_wf_at(pre.cpu_fp.view().view(), pre.cpu_arr, cpu_id);
}

/// CR3/PCID leaf of `scheduler_context_switch_eof_subsystems`, kept apart from the thread-map reveals.
proof fn scheduler_context_switch_eof_cpu_hw_cr3_pcid(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pcid_valid(pre.prc_mp.spec_index(next_process).view_rodata().view().pcid)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& pre.thrd_mp.spec_index(prev).view().syscall_progress.view() is None
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(sched_ptr).shards.inv(),
        post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
    ensures
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
{
    hide(Seq::contains);
    reveal(scheduler_context_switch_eof_transition_framing);
    reveal(process_thread_wf); reveal(process_pagetable_wf); reveal(pagetable_objects_wf); reveal(PageTableHigher::table_pages_wf); reveal(cpu_hw_cr3_pcid_wf);
}

pub(super) proof fn scheduler_context_switch_eof_memory(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(sched_ptr).shards.inv(),
        post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
    ensures
        post.memory_management_inv(),
{
    hide(Seq::contains);
    reveal(scheduler_context_switch_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
        container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
        container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
    };
}

pub(super) proof fn scheduler_context_switch_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr)
    requires
        pre.inv(),
        scheduler_context_switch_eof_transition_framing(pre, post, cpu_id, sched_ptr, next_thread),
        ({
            let old_cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
            let next_process = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
            let queue_before = pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& !(old_cpu.state is Off)
            &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& pre.prc_mp.dom().contains(next_process)
            &&& pre.sched_mp.dom().contains(sched_ptr)
            &&& pre.ctn_mp.dom().contains(old_cpu.owning_ctn)
            &&& pcid_valid(pre.prc_mp.spec_index(next_process).view_rodata().view().pcid)
            &&& pre.thrd_mp.spec_index(next_thread).view().state is SCHEDULED
            &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == old_cpu.owning_ctn
            &&& pre.thrd_mp.spec_index(next_thread).view().owning_ctn == old_cpu.owning_ctn
            &&& pre.ctn_mp.spec_index(old_cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& queue_before.view().len() > 0
            &&& queue_before.view()[0] == next_thread
            &&& (old_cpu.current_thrd is Some ==> {
                let prev = old_cpu.current_thrd.unwrap();
                &&& prev != next_thread
                &&& pre.thrd_mp.dom().contains(prev)
                &&& pre.thrd_mp.spec_index(prev).view().state == (ThreadState::RUNNING { cpu_id })
                &&& pre.thrd_mp.spec_index(prev).view().syscall_progress.view() is None
                &&& !queue_before.map().remove(pre.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr())
            })
        }),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        post.pcid_needflush.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(sched_ptr).shards.inv(),
        post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
    ensures
        post.inv(),
        post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        post.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(pre.thrd_mp.spec_index(next_thread).view().owning_prc),
        post.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(next_thread),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd != Some(next_thread),
        post.thrd_mp.spec_index(next_thread).view().state == (ThreadState::RUNNING { cpu_id }),
        post.thrd_mp.spec_index(next_thread).view().pending_ret is None,
        post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom().insert(cpu_id),
        post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id),
        post.cpu_trap_frame.view().view()[cpu_id].value() == pre.thrd_mp.spec_index(next_thread).view().trap_frame.view()->Some_0,
        scheduler_shards_of(post.sched_mp.spec_index(sched_ptr)) == scheduler_shards_of(pre.sched_mp.spec_index(sched_ptr)).update(cpu_id as int,
            match pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd {
                Some(previous) => pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().skip(1).push(previous),
                None => pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().skip(1),
            }),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some ==> {
            let previous = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd.unwrap();
            &&& post.thrd_mp.spec_index(previous).view().state == (ThreadState::SCHEDULED { cpu_id })
            &&& post.thrd_mp.spec_index(previous).view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view()[cpu_id].value())
        },
        forall|other_cpu: CpuId| #![trigger post.cpu_arr.spec_index(other_cpu)]
            index_valid(NUM_CPUS, other_cpu) && other_cpu != cpu_id ==> post.cpu_arr.spec_index(other_cpu) == pre.cpu_arr.spec_index(other_cpu),
{
    reveal(scheduler_context_switch_eof_transition_framing);
    scheduler_context_switch_eof_subsystems(pre, post, cpu_id, sched_ptr, next_thread);
    scheduler_context_switch_eof_memory(pre, post, cpu_id, sched_ptr, next_thread);
    assert(scheduler_shards_of(post.sched_mp.spec_index(sched_ptr)) =~= scheduler_shards_of(pre.sched_mp.spec_index(sched_ptr)).update(cpu_id as int,
        match pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd {
            Some(previous) => pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().skip(1).push(previous),
            None => pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().skip(1),
        })) by { reveal(scheduler_shards_of); };
    scheduler_context_switch_eof_process_management_inv(pre, post, cpu_id, sched_ptr, next_thread);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_dirty_map_covers_nonempty_caches);
        reveal(process_pagetable_wf); reveal(process_objects_wf); reveal(container_process_wf); reveal(process_thread_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        reveal(cpu_tlb_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(next_thread).view().owning_prc);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        reveal(cpu_structure_cache_wf); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, pre.thrd_mp.spec_index(next_thread).view().owning_prc);
    };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id);
    };
    assert(post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len());
    one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, cpu_id);
}
}
