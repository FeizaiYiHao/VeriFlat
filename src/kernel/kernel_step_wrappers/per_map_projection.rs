use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// Unchanged container nonlock fields, quotas, and container lock owners project to an unchanged container map.
pub proof fn kernel_container_nonlock_fields_and_locks_unchanged_implies_u_container_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures kernel_k_to_kernel_u_unfolded(*post).ctn_mp == kernel_k_to_kernel_u_unfolded(*pre).ctn_mp,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Unchanged process and table nonlock fields and lock owners project to an unchanged process map.
pub proof fn kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre: &KernelK, post: &KernelK)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp),
        kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
    ensures kernel_k_to_kernel_u_unfolded(*post).prc_mp == kernel_k_to_kernel_u_unfolded(*pre).prc_mp,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_process_nonlock_fields_unchanged); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// Unchanged endpoint nonlock fields and lock owners project to an unchanged endpoint map.
pub proof fn kernel_endpoint_nonlock_fields_and_locks_unchanged_implies_u_endpoint_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread(),
    ensures kernel_k_to_kernel_u_unfolded(*post).edp_mp == kernel_k_to_kernel_u_unfolded(*pre).edp_mp,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

/// Cpu `cpu_id` entering `state` with no current process or thread and resting in the running state `state` implies,
/// every other cpu and every cpu lock owner unchanged, projects to that cpu-array update.
pub proof fn kernel_cpu_state_set_and_current_cleared_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId, state: CpuState)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(state)),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> {
                let a = pre.cpu_arr.spec_index(i).value.view().view();
                let b = post.cpu_arr.spec_index(i).value.view().view();
                &&& b.owning_ctn == a.owning_ctn
                &&& b.state == if i == cpu_id { state } else { a.state }
                &&& b.current_prc == if i == cpu_id { None } else { a.current_prc }
                &&& b.current_thrd == if i == cpu_id { None } else { a.current_thrd }
                &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
            },
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { state, op: cpu_op_after_step(state), current_prc: None, current_thrd: None, ..pre_u.cpu_arr[cpu_id as int] })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { state, op: cpu_op_after_step(state), current_prc: None, current_thrd: None, ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); }
    });
}

/// The IPC block fields project to the thread map with only the blocking thread waiting on the endpoint.
pub proof fn kernel_ipc_block_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, )
    requires
        kernel_ipc_block_fields(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.thrd_mp == pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                state: waiting_state, blocking_edp_ptr: Some(edp_ptr), ipc_payload: payload, ..pre_u.thrd_mp.spec_index(thrd_ptr)
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_block_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        state: waiting_state, blocking_edp_ptr: Some(edp_ptr), ipc_payload: payload, ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The IPC block fields project to the endpoint map with only the blocking thread appended to the endpoint queue.
pub proof fn kernel_ipc_block_fields_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, )
    requires kernel_ipc_block_fields(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let endpoint = pre_u.edp_mp.spec_index(edp_ptr);
            post_u.edp_mp == pre_u.edp_mp.insert(edp_ptr, EndpointU {
                queue: endpoint.queue.push(thrd_ptr),
                queue_state: if endpoint.queue.len() == 0 {
                    match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
                } else { endpoint.queue_state },
                ..endpoint
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_block_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let endpoint = pre_u.edp_mp.spec_index(edp_ptr);
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp.insert(edp_ptr, EndpointU {
        queue: endpoint.queue.push(thrd_ptr),
        queue_state: if endpoint.queue.len() == 0 {
            match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
        } else { endpoint.queue_state },
        ..endpoint
    }), e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

/// The call-handoff fields project to the cpu array with only `cpu_id` switched to the callee.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_cpu_array(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU {
                current_prc: Some(pre_u.thrd_mp.spec_index(callee_ptr).owning_prc), current_thrd: Some(callee_ptr), ..pre_u.cpu_arr[cpu_id as int]
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_call_handoff_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); } if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_user_projection_at(pre, cpu_id); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU {
        current_prc: Some(pre_u.thrd_mp.spec_index(callee_ptr).owning_prc), current_thrd: Some(callee_ptr), ..pre_u.cpu_arr[cpu_id as int]
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
}

/// The call-handoff fields project to the thread map with the caller waiting for the reply and the callee running.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires
        kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let caller = pre_u.thrd_mp.spec_index(caller_ptr);
            let callee = pre_u.thrd_mp.spec_index(callee_ptr);
            post_u.thrd_mp == pre_u.thrd_mp.insert(caller_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), ..caller })
                .insert(callee_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), last_cpu: cpu_id, blocking_edp_ptr: None, ..callee })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    assert(post.cpu_fp.view().view().len() == NUM_CPUS) by { reveal(cpu_fp_wf); };
    reveal(kernel_ipc_call_handoff_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); } if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let caller = pre_u.thrd_mp.spec_index(caller_ptr);
    let callee = pre_u.thrd_mp.spec_index(callee_ptr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(caller_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), ..caller })
        .insert(callee_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), last_cpu: cpu_id, blocking_edp_ptr: None, ..callee }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); }
        if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The call-handoff fields project to the endpoint map with only the callee dequeued from the endpoint.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let endpoint = pre_u.edp_mp.spec_index(edp_ptr);
            post_u.edp_mp == pre_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_call_handoff_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.edp_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let endpoint = pre_u.edp_mp.spec_index(edp_ptr);
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }), e => {
        if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); }
        if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); }
    });
}

/// The cpu-off fields project to the container map with the requeued thread and the cleared request bit of the cpu's container.
pub proof fn kernel_cpu_went_off_fields_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool)
    requires
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        kernel_cpu_went_off_fields(pre, post, cpu_id, flushed_default_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let cpu = pre_u.cpu_arr[cpu_id as int];
            let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
            post_u.ctn_mp == pre_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
                run_queues: match cpu.current_thrd {
                    Some(prev) => container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(prev)),
                    None => container.run_queues,
                },
                cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
                ..container
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_cpu_went_off_fields); reveal(container_cpu_set_wf);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post); kernel_cpu_user_projection_at(pre, cpu_id);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
    let new_c = ContainerU {
        run_queues: match cpu.current_thrd {
            Some(prev) => container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(prev)),
            None => container.run_queues,
        },
        cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
        ..container
    };
    assert(post_u.ctn_mp[cpu.owning_ctn] == new_c) by {
        kernel_container_user_projection_at(pre, cpu.owning_ctn); kernel_container_user_projection_at(post, cpu.owning_ctn);
    };
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(cpu.owning_ctn, new_c), c => {
        if pre.ctn_mp.dom().contains(c) && c != cpu.owning_ctn { kernel_container_user_projection_at(pre, c); kernel_container_user_projection_at(post, c); }
    });
}

/// The cpu-off fields project to the thread map with only the cpu's running thread, if any, requeued.
pub proof fn kernel_cpu_went_off_fields_implies_u_thread_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool)
    requires
        kernel_cpu_went_off_fields(pre, post, cpu_id, flushed_default_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.thrd_mp == match pre_u.cpu_arr[cpu_id as int].current_thrd {
                Some(prev) => pre_u.thrd_mp.insert(prev, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..pre_u.thrd_mp.spec_index(prev)
                }),
                None => pre_u.thrd_mp,
            }
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_cpu_went_off_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post); kernel_cpu_user_projection_at(pre, cpu_id);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    match pre_u.cpu_arr[cpu_id as int].current_thrd {
        Some(prev) => {
            assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(prev, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..pre_u.thrd_mp.spec_index(prev)
            }), t => {
                if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); kernel_thread_user_projection_at(post, t); }
                thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
                let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
                if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
            });
        },
        None => {
            assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, t => {
                if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); kernel_thread_user_projection_at(post, t); }
                thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
                let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
                if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
            });
        },
    }
}

/// The page-owner move changes the process map projection at most in the window locks of the write-held table `table`, whose
/// mappings are equal.
pub proof fn kernel_thread_quota_and_page_owner_changed_implies_u_process_map(pre: &KernelK, post: &KernelK, lctx: &LocalContext, table: RwLockPageTableRoot)
    requires
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        post.prc_mp == pre.prc_mp,
        post.it_mp == pre.it_mp,
        post.pt_mp.unchanged_except(&pre.pt_mp, table),
        post.pt_lower.view() == pre.pt_lower.view().insert(table, post.pt_lower.view().spec_index(table)),
        pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        post.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Write),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_1g(),
        post.pt_mp.spec_index(table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(table).view().higher.pci.mapping_counts(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let owner = pre.pt_mp.spec_index(table).view().higher.prc_ptr;
            kernel_k_to_kernel_u(*post).prc_mp == if a.prc_mp.dom().contains(owner) && a.prc_mp[owner].pt is Some {
                a.prc_mp.insert(owner, ProcessU {
                    pt: Some(PageTableU { pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks, ..a.prc_mp[owner].pt->Some_0 }),
                    ..a.prc_mp[owner]
                })
            } else { a.prc_mp }
        }),
{
    pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); process_pagetable_wf_pagetable_at(pre.prc_mp, pre.pt_mp, table);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let owner = pre.pt_mp.spec_index(table).view().higher.prc_ptr;
    if a.prc_mp.dom().contains(owner) && a.prc_mp[owner].pt is Some {
        assert_maps_equal!(b.prc_mp, a.prc_mp.insert(owner, ProcessU {
            pt: Some(PageTableU { pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks, ..a.prc_mp[owner].pt->Some_0 }),
            ..a.prc_mp[owner]
        }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p); });
    } else {
        assert_maps_equal!(b.prc_mp, a.prc_mp, p => {
            if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p);
        });
    }
}

/// The write-held thread `thread` losing one 4K quota projects to that thread-map update.
pub proof fn kernel_thread_quota_and_page_owner_changed_implies_u_thread_map(pre: &KernelK, post: &KernelK, lctx: &LocalContext, thread: RwLockThreadPtr)
    requires
        pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        post.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thread, TypedLockMode::Write),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        kernel_thread_quota_4k_changed(pre, post, thread, -1),
        post.thrd_mp.spec_index(thread).view().syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress,
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            b.thrd_mp == a.thrd_mp.insert(thread, ThreadU { quota_4k: (a.thrd_mp[thread].quota_4k - 1) as usize, ..a.thrd_mp[thread] })
        }),
{
    pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_quota_4k_changed);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(b.thrd_mp, a.thrd_mp.insert(thread, ThreadU { quota_4k: (a.thrd_mp[thread].quota_4k - 1) as usize, ..a.thrd_mp[thread] }), p => {
        if p != thread && post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, p); } else {
            if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); }
        }
    });
}

/// Moving `page` from the owned pages of `source` to those of `target` projects to that container-map update.
pub proof fn kernel_thread_quota_and_page_owner_changed_implies_u_container_map(pre: &KernelK, post: &KernelK, source: RwLockContainerPtr, target: RwLockContainerPtr, page: PagePtr)
    requires
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..*pre }),
        source != target,
        pre.ctn_mp.dom().contains(source),
        pre.ctn_mp.dom().contains(target),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) ==> {
            &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
            &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
            &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
            &&& post.ctn_mp.spec_index(c).write_owner_u() == pre.ctn_mp.spec_index(c).write_owner_u()
            &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
            &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            &&& post.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == source { pre.ctn_mp.spec_index(c).view().owned_pgs.view().remove(page) }
                else if c == target { pre.ctn_mp.spec_index(c).view().owned_pgs.view().insert(page) } else { pre.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            b.ctn_mp == a.ctn_mp.insert(source, ContainerU { owned_pgs: a.ctn_mp[source].owned_pgs.remove(page), ..a.ctn_mp[source] })
                .insert(target, ContainerU { owned_pgs: a.ctn_mp[target].owned_pgs.insert(page), ..a.ctn_mp[target] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let x = ContainerU { owned_pgs: a.ctn_mp[source].owned_pgs.remove(page), ..a.ctn_mp[source] };
    let y = ContainerU { owned_pgs: a.ctn_mp[target].owned_pgs.insert(page), ..a.ctn_mp[target] };
    assert(b.ctn_mp[source] == x) by { kernel_container_projection_at(pre, source); kernel_container_projection_at(post, source); };
    assert(b.ctn_mp[target] == y) by { kernel_container_projection_at(pre, target); kernel_container_projection_at(post, target); };
    assert_maps_equal!(b.ctn_mp, a.ctn_mp.insert(source, x).insert(target, y), p => {
        if pre.ctn_mp.dom().contains(p) && p != source && p != target { kernel_container_projection_at(pre, p); kernel_container_projection_at(post, p); }
    });
}

/// Only the lock mode of cpu `cpu_id` changing, to `mode`, and its running state projects to that cpu-array update.
pub proof fn kernel_cpu_lock_mode_changed_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId, mode: LockStateU)
    requires
        index_valid(NUM_CPUS, cpu_id),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == mode,
    ensures
        kernel_k_to_kernel_u(*post).cpu_arr == kernel_k_to_kernel_u(*pre).cpu_arr.update(cpu_id as int, CpuU {
            lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int]
        }),
{
    reveal(kernel_cpu_nonlock_fields_unchanged); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(b.cpu_arr == a.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..a.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
}

/// Only the lock modes of `container` and, with `cpu_set_unlocked`, of its cpu set changing, to `mode`, project to that container-map update.
pub proof fn kernel_container_lock_mode_changed_implies_u_container_map(
    pre: &KernelK, post: &KernelK, container: Option<RwLockContainerPtr>, mode: LockStateU, cpu_set_unlocked: Option<KernelK>,
)
    requires
        match container {
            Some(c) => {
                &&& pre.ctn_mp.dom().contains(c)
                &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, c)
                &&& post.ctn_mp.spec_index(c).lock_state_u() == mode
            },
            None => post.ctn_mp == pre.ctn_mp,
        },
        match cpu_set_unlocked {
            Some(mid) => {
                let s = post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set;
                &&& container is Some
                &&& container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)
                &&& *post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..mid })
                &&& post.cpu_set_mp.unchanged_except(&mid.cpu_set_mp, s)
                &&& post.cpu_set_mp.spec_index(s).lock_state_u() == mode
                &&& post.cpu_set_mp.spec_index(s).being_killed() == mid.cpu_set_mp.spec_index(s).being_killed()
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)
            },
            None => kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).ctn_mp == match container {
                Some(c) => old_u.ctn_mp.insert(c, ContainerU {
                    lock_state: mode, write_owner: if mode is WriteLocked { post.ctn_mp.spec_index(c).write_owner_u() } else { None },
                    cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.ctn_mp[c].cpu_set_lock }, ..old_u.ctn_mp[c]
                }),
                None => old_u.ctn_mp,
            }
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    match container {
        Some(c) => {
            let new_c = ContainerU {
                lock_state: mode, write_owner: if mode is WriteLocked { post.ctn_mp.spec_index(c).write_owner_u() } else { None },
                cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.ctn_mp[c].cpu_set_lock }, ..old_u.ctn_mp[c]
            };
            assert(new_u.ctn_mp[c] == new_c) by { kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); reveal(container_cpu_set_wf); };
            assert_maps_equal!(new_u.ctn_mp, old_u.ctn_mp.insert(c, new_c), p => {
                if pre.ctn_mp.dom().contains(p) && p != c { kernel_container_projection_at(pre, p); kernel_container_projection_at(post, p); reveal(container_cpu_set_wf); }
            });
        },
        None => {
            assert_maps_equal!(new_u.ctn_mp, old_u.ctn_mp, p => {
                if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); kernel_container_projection_at(post, p); reveal(container_cpu_set_wf); }
            });
        },
    }
}

/// Only the lock modes of `prc_ptr` and, with `pagetable`, of its pagetable changing, to `mode`, project to that process-map update.
pub proof fn kernel_process_lock_mode_changed_implies_u_process_map(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, mode: LockStateU, pagetable: bool)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        post.it_mp == pre.it_mp,
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).lock_state_u() == mode,
        kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        if pagetable {
            let table = post.prc_mp.spec_index(prc_ptr).view().pt_ptr;
            &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
            &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
            &&& post.pt_mp.spec_index(table).lock_state_u() == mode
        } else { post.pt_mp == pre.pt_mp },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).prc_mp == old_u.prc_mp.insert(prc_ptr, ProcessU {
                lock_state: mode,
                pt: if pagetable { Some(PageTableU { lock_state: mode, ..old_u.prc_mp[prc_ptr].pt->Some_0 }) } else { old_u.prc_mp[prc_ptr].pt },
                ..old_u.prc_mp[prc_ptr]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_process_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.prc_mp, old_u.prc_mp.insert(prc_ptr, ProcessU {
        lock_state: mode,
        pt: if pagetable { Some(PageTableU { lock_state: mode, ..old_u.prc_mp[prc_ptr].pt->Some_0 }) } else { old_u.prc_mp[prc_ptr].pt },
        ..old_u.prc_mp[prc_ptr]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(process_pagetable_wf);
    });
}

/// Only the lock mode of `thrd_ptr` changing, to `mode`, projects to that thread-map update.
pub proof fn kernel_thread_lock_mode_changed_implies_u_thread_map(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr, mode: LockStateU)
    requires
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).lock_state_u() == mode,
        kernel_thread_nonlock_fields_unchanged(pre.thrd_mp, post.thrd_mp),
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (post.cpu_op.view().view()[i as int] is User) == (pre.cpu_op.view().view()[i as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        kernel_k_to_kernel_u(*post).thrd_mp == kernel_k_to_kernel_u(*pre).thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..kernel_k_to_kernel_u(*pre).thrd_mp.spec_index(thrd_ptr) }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.thrd_mp, old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
            thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        }
    });
}

/// Only the lock mode of `edp_ptr`, if any, changing, to `mode`, projects to that endpoint-map update.
pub proof fn kernel_endpoint_lock_mode_changed_implies_u_endpoint_map(pre: &KernelK, post: &KernelK, edp_ptr: Option<RwLockEndpointPtr>, mode: LockStateU)
    requires
        match edp_ptr {
            Some(e) => post.edp_mp.unchanged_except(&pre.edp_mp, e) && post.edp_mp.spec_index(e).lock_state_u() == mode,
            None => post.edp_mp == pre.edp_mp,
        },
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
    ensures
        kernel_k_to_kernel_u(*post).edp_mp == match edp_ptr {
            Some(e) => kernel_k_to_kernel_u(*pre).edp_mp.insert(e, EndpointU { lock_state: mode, ..kernel_k_to_kernel_u(*pre).edp_mp.spec_index(e) }),
            None => kernel_k_to_kernel_u(*pre).edp_mp,
        },
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_endpoint_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    match edp_ptr {
        Some(e) => {
            assert_maps_equal!(new_u.edp_mp, old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }), p => {
                if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
            });
        },
        None => { assert_maps_equal!(new_u.edp_mp, old_u.edp_mp, p => {
            if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
        }); },
    }
}

} // verus!
