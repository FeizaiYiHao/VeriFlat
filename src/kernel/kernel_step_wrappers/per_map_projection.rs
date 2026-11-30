use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// Unchanged container nonlock fields, quotas, and container lock owners project to an unchanged container map.
pub proof fn kernel_container_nonlock_fields_and_locks_unchanged_implies_u_container_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).lock_process_owner_u() == pre.ctn_mp.spec_index(p).lock_process_owner_u(),
    ensures kernel_k_user_projection(*post).container_map == kernel_k_user_projection(*pre).container_map,
{
    hide(kernel_k_user_projection);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_maps_equal!(post_u.container_map, pre_u.container_map, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Unchanged process and table nonlock fields and lock owners project to an unchanged process map.
pub proof fn kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre: &KernelK, post: &KernelK)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp),
        kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
    ensures kernel_k_user_projection(*post).process_map == kernel_k_user_projection(*pre).process_map,
{
    hide(kernel_k_user_projection);
    reveal(kernel_process_nonlock_fields_unchanged); kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_maps_equal!(post_u.process_map, pre_u.process_map, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// Unchanged endpoint nonlock fields and lock owners project to an unchanged endpoint map.
pub proof fn kernel_endpoint_nonlock_fields_and_locks_unchanged_implies_u_endpoint_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread(),
    ensures kernel_k_user_projection(*post).endpoint_map == kernel_k_user_projection(*pre).endpoint_map,
{
    hide(kernel_k_user_projection);
    reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map, e => { if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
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
                &&& b.owning_container == a.owning_container
                &&& b.state == if i == cpu_id { state } else { a.state }
                &&& b.current_process == if i == cpu_id { None } else { a.current_process }
                &&& b.current_thread == if i == cpu_id { None } else { a.current_thread }
                &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
            },
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU { state, op: cpu_op_after_step(state), current_process: None, current_thread: None, ..pre_u.cpu_array[cpu_id as int] })
        }),
{
    hide(kernel_k_user_projection);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU { state, op: cpu_op_after_step(state), current_process: None, current_thread: None, ..pre_u.cpu_array[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); }
    });
}

/// The IPC block fields project to the thread map with only the blocking thread waiting on the endpoint.
pub proof fn kernel_ipc_block_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IPCPayLoad, flushed_default_pcid: bool, )
    requires
        kernel_ipc_block_fields(pre, post, cpu_id, thrd_ptr, ep_ptr, ep_idx, waiting_state, payload, flushed_default_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            post_u.thread_map == pre_u.thread_map.insert(thrd_ptr, ThreadU {
                state: waiting_state, blocking_endpoint_ptr: Some(ep_ptr), ipc_payload: payload, ..pre_u.thread_map.spec_index(thrd_ptr)
            })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_ipc_block_fields);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(thrd_ptr, ThreadU {
        state: waiting_state, blocking_endpoint_ptr: Some(ep_ptr), ipc_payload: payload, ..pre_u.thread_map.spec_index(thrd_ptr)
    }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The IPC block fields project to the endpoint map with only the blocking thread appended to the endpoint queue.
pub proof fn kernel_ipc_block_fields_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IPCPayLoad, flushed_default_pcid: bool, )
    requires kernel_ipc_block_fields(pre, post, cpu_id, thrd_ptr, ep_ptr, ep_idx, waiting_state, payload, flushed_default_pcid),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            let endpoint = pre_u.endpoint_map.spec_index(ep_ptr);
            post_u.endpoint_map == pre_u.endpoint_map.insert(ep_ptr, EndpointU {
                queue: endpoint.queue.push(thrd_ptr),
                queue_state: if endpoint.queue.len() == 0 {
                    match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
                } else { endpoint.queue_state },
                ..endpoint
            })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_ipc_block_fields);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    let endpoint = pre_u.endpoint_map.spec_index(ep_ptr);
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map.insert(ep_ptr, EndpointU {
        queue: endpoint.queue.push(thrd_ptr),
        queue_state: if endpoint.queue.len() == 0 {
            match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
        } else { endpoint.queue_state },
        ..endpoint
    }), e => { if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

/// The call-handoff fields project to the cpu array with only `cpu_id` switched to the callee.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_cpu_array(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
                current_process: Some(pre_u.thread_map.spec_index(callee_ptr).owning_proc), current_thread: Some(callee_ptr), ..pre_u.cpu_array[cpu_id as int]
            })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_ipc_call_handoff_fields);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); } if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_user_projection_at(pre, cpu_id); }
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
        current_process: Some(pre_u.thread_map.spec_index(callee_ptr).owning_proc), current_thread: Some(callee_ptr), ..pre_u.cpu_array[cpu_id as int]
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
}

/// The call-handoff fields project to the thread map with the caller waiting for the reply and the callee running.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires
        kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt, flushed_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            let caller = pre_u.thread_map.spec_index(caller_ptr);
            let callee = pre_u.thread_map.spec_index(callee_ptr);
            post_u.thread_map == pre_u.thread_map.insert(caller_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), ..caller })
                .insert(callee_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), last_cpu: cpu_id, blocking_endpoint_ptr: None, ..callee })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_ipc_call_handoff_fields); kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); } if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); }
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    let caller = pre_u.thread_map.spec_index(caller_ptr);
    let callee = pre_u.thread_map.spec_index(callee_ptr);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(caller_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), ..caller })
        .insert(callee_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), last_cpu: cpu_id, blocking_endpoint_ptr: None, ..callee }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); }
        if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The call-handoff fields project to the endpoint map with only the callee dequeued from the endpoint.
pub proof fn kernel_ipc_call_handoff_fields_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, ep_ptr, ep_idx, callee_ptr, in_interrupt, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            let endpoint = pre_u.endpoint_map.spec_index(ep_ptr);
            post_u.endpoint_map == pre_u.endpoint_map.insert(ep_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_ipc_call_handoff_fields);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post);
    if pre.ep_mp.dom().contains(ep_ptr) { kernel_endpoint_user_projection_at(pre, ep_ptr); }
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    let endpoint = pre_u.endpoint_map.spec_index(ep_ptr);
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map.insert(ep_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }), e => {
        if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); }
        if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); }
    });
}

/// The cpu-off fields project to the container map with the requeued thread and the cleared request bit of the cpu's container.
pub proof fn kernel_cpu_went_off_fields_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool)
    requires
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        kernel_cpu_went_off_fields(pre, post, cpu_id, flushed_default_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).lock_process_owner_u() == pre.ctn_mp.spec_index(p).lock_process_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            let cpu = pre_u.cpu_array[cpu_id as int];
            let container = pre_u.container_map.spec_index(cpu.owning_container);
            post_u.container_map == pre_u.container_map.insert(cpu.owning_container, ContainerU {
                scheduler: match cpu.current_thread {
                    Some(prev) => container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(prev)),
                    None => container.scheduler,
                },
                cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
                ..container
            })
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_cpu_went_off_fields); reveal(container_cpu_set_wf);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post); kernel_cpu_user_projection_at(pre, cpu_id);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    let cpu = pre_u.cpu_array[cpu_id as int];
    let container = pre_u.container_map.spec_index(cpu.owning_container);
    let new_c = ContainerU {
        scheduler: match cpu.current_thread {
            Some(prev) => container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(prev)),
            None => container.scheduler,
        },
        cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false),
        ..container
    };
    assert(post_u.container_map[cpu.owning_container] == new_c) by {
        kernel_container_user_projection_at(pre, cpu.owning_container); kernel_container_user_projection_at(post, cpu.owning_container);
    };
    assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(cpu.owning_container, new_c), c => {
        if pre.ctn_mp.dom().contains(c) && c != cpu.owning_container { kernel_container_user_projection_at(pre, c); kernel_container_user_projection_at(post, c); }
    });
}

/// The cpu-off fields project to the thread map with only the cpu's running thread, if any, requeued.
pub proof fn kernel_cpu_went_off_fields_implies_u_thread_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool)
    requires
        kernel_cpu_went_off_fields(pre, post, cpu_id, flushed_default_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_user_projection(*pre);
            let post_u = kernel_k_user_projection(*post);
            post_u.thread_map == match pre_u.cpu_array[cpu_id as int].current_thread {
                Some(prev) => pre_u.thread_map.insert(prev, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..pre_u.thread_map.spec_index(prev)
                }),
                None => pre_u.thread_map,
            }
        }),
{
    hide(kernel_k_user_projection);
    reveal(kernel_cpu_went_off_fields);
    kernel_k_user_projection_implies_domains_and_scalars_from_k(pre); kernel_k_user_projection_implies_domains_and_scalars_from_k(post); kernel_cpu_user_projection_at(pre, cpu_id);
    let pre_u = kernel_k_user_projection(*pre);
    let post_u = kernel_k_user_projection(*post);
    match pre_u.cpu_array[cpu_id as int].current_thread {
        Some(prev) => {
            assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(prev, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..pre_u.thread_map.spec_index(prev)
            }), t => {
                if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); kernel_thread_user_projection_at(post, t); }
                thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
                let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
                if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
            });
        },
        None => {
            assert_maps_equal!(post_u.thread_map, pre_u.thread_map, t => {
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
            let owner = pre.pt_mp.spec_index(table).view().higher.proc_ptr;
            kernel_k_to_kernel_u(*post).process_map == if a.process_map.dom().contains(owner) && a.process_map[owner].pagetable is Some {
                a.process_map.insert(owner, ProcessU {
                    pagetable: Some(PageTableU { pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks, ..a.process_map[owner].pagetable->Some_0 }),
                    ..a.process_map[owner]
                })
            } else { a.process_map }
        }),
{
    pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); process_pagetable_wf_pagetable_at(pre.prc_mp, pre.pt_mp, table);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let owner = pre.pt_mp.spec_index(table).view().higher.proc_ptr;
    if a.process_map.dom().contains(owner) && a.process_map[owner].pagetable is Some {
        assert_maps_equal!(b.process_map, a.process_map.insert(owner, ProcessU {
            pagetable: Some(PageTableU { pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks, ..a.process_map[owner].pagetable->Some_0 }),
            ..a.process_map[owner]
        }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p); });
    } else {
        assert_maps_equal!(b.process_map, a.process_map, p => {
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
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            b.thread_map == a.thread_map.insert(thread, ThreadU { quota_4k: (a.thread_map[thread].quota_4k - 1) as usize, ..a.thread_map[thread] })
        }),
{
    pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_quota_4k_changed);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(b.thread_map, a.thread_map.insert(thread, ThreadU { quota_4k: (a.thread_map[thread].quota_4k - 1) as usize, ..a.thread_map[thread] }), p => {
        if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); }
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
            &&& post.ctn_mp.spec_index(c).lock_process_owner_u() == pre.ctn_mp.spec_index(c).lock_process_owner_u()
            &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
            &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pages: post.ctn_mp.spec_index(c).view().owned_pages, ..pre.ctn_mp.spec_index(c).view() })
            &&& post.ctn_mp.spec_index(c).view().owned_pages.view() == if c == source { pre.ctn_mp.spec_index(c).view().owned_pages.view().remove(page) }
                else if c == target { pre.ctn_mp.spec_index(c).view().owned_pages.view().insert(page) } else { pre.ctn_mp.spec_index(c).view().owned_pages.view() }
        },
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            b.container_map == a.container_map.insert(source, ContainerU { owned_pages: a.container_map[source].owned_pages.remove(page), ..a.container_map[source] })
                .insert(target, ContainerU { owned_pages: a.container_map[target].owned_pages.insert(page), ..a.container_map[target] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let x = ContainerU { owned_pages: a.container_map[source].owned_pages.remove(page), ..a.container_map[source] };
    let y = ContainerU { owned_pages: a.container_map[target].owned_pages.insert(page), ..a.container_map[target] };
    assert(b.container_map[source] == x) by { kernel_container_projection_at(pre, source); kernel_container_projection_at(post, source); };
    assert(b.container_map[target] == y) by { kernel_container_projection_at(pre, target); kernel_container_projection_at(post, target); };
    assert_maps_equal!(b.container_map, a.container_map.insert(source, x).insert(target, y), p => {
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
        kernel_k_to_kernel_u(*post).cpu_array == kernel_k_to_kernel_u(*pre).cpu_array.update(cpu_id as int, CpuU {
            lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..kernel_k_to_kernel_u(*pre).cpu_array[cpu_id as int]
        }),
{
    reveal(kernel_cpu_nonlock_fields_unchanged); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(b.cpu_array == a.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..a.cpu_array[cpu_id as int] }), i => {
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
            kernel_k_to_kernel_u(*post).container_map == match container {
                Some(c) => old_u.container_map.insert(c, ContainerU {
                    lock_state: mode, lock_process_owner: if mode is WriteLocked { post.ctn_mp.spec_index(c).lock_process_owner_u() } else { None },
                    cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.container_map[c].cpu_set_lock }, ..old_u.container_map[c]
                }),
                None => old_u.container_map,
            }
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    match container {
        Some(c) => {
            let new_c = ContainerU {
                lock_state: mode, lock_process_owner: if mode is WriteLocked { post.ctn_mp.spec_index(c).lock_process_owner_u() } else { None },
                cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.container_map[c].cpu_set_lock }, ..old_u.container_map[c]
            };
            assert(new_u.container_map[c] == new_c) by { kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); reveal(container_cpu_set_wf); };
            assert_maps_equal!(new_u.container_map, old_u.container_map.insert(c, new_c), p => {
                if pre.ctn_mp.dom().contains(p) && p != c { kernel_container_projection_at(pre, p); kernel_container_projection_at(post, p); reveal(container_cpu_set_wf); }
            });
        },
        None => {
            assert_maps_equal!(new_u.container_map, old_u.container_map, p => {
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
            pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        if pagetable {
            let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
            &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
            &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
            &&& post.pt_mp.spec_index(table).lock_state_u() == mode
        } else { post.pt_mp == pre.pt_mp },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).process_map == old_u.process_map.insert(prc_ptr, ProcessU {
                lock_state: mode,
                pagetable: if pagetable { Some(PageTableU { lock_state: mode, ..old_u.process_map[prc_ptr].pagetable->Some_0 }) } else { old_u.process_map[prc_ptr].pagetable },
                ..old_u.process_map[prc_ptr]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_process_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.process_map, old_u.process_map.insert(prc_ptr, ProcessU {
        lock_state: mode,
        pagetable: if pagetable { Some(PageTableU { lock_state: mode, ..old_u.process_map[prc_ptr].pagetable->Some_0 }) } else { old_u.process_map[prc_ptr].pagetable },
        ..old_u.process_map[prc_ptr]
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
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (post.cpu_op.view().view()[i as int] is User) == (pre.cpu_op.view().view()[i as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        kernel_k_to_kernel_u(*post).thread_map == kernel_k_to_kernel_u(*pre).thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..kernel_k_to_kernel_u(*pre).thread_map.spec_index(thrd_ptr) }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.thread_map, old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
    });
}

/// Only the lock mode of `ep_ptr`, if any, changing, to `mode`, projects to that endpoint-map update.
pub proof fn kernel_endpoint_lock_mode_changed_implies_u_endpoint_map(pre: &KernelK, post: &KernelK, ep_ptr: Option<RwLockEndpointPtr>, mode: LockStateU)
    requires
        match ep_ptr {
            Some(e) => post.ep_mp.unchanged_except(&pre.ep_mp, e) && post.ep_mp.spec_index(e).lock_state_u() == mode,
            None => post.ep_mp == pre.ep_mp,
        },
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
    ensures
        kernel_k_to_kernel_u(*post).endpoint_map == match ep_ptr {
            Some(e) => kernel_k_to_kernel_u(*pre).endpoint_map.insert(e, EndpointU { lock_state: mode, ..kernel_k_to_kernel_u(*pre).endpoint_map.spec_index(e) }),
            None => kernel_k_to_kernel_u(*pre).endpoint_map,
        },
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_endpoint_nonlock_fields_unchanged);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    match ep_ptr {
        Some(e) => {
            assert_maps_equal!(new_u.endpoint_map, old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }), p => {
                if pre.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
            });
        },
        None => { assert_maps_equal!(new_u.endpoint_map, old_u.endpoint_map, p => {
            if pre.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
        }); },
    }
}

/// Changing only the lock mode and op of cpu `cpu_id` projects to that cpu slot taking its new lock mode and op.
pub proof fn kernel_cpu_lock_and_op_changed_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, cpu_id),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
                lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
        lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int]
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
}

/// Changing only the lock mode and lock owner of container `ctn_ptr` projects to that container taking its new
/// lock mode and lock owner.
pub proof fn kernel_container_lock_changed_implies_u_container_map(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        post.cpu_set_mp == pre.cpu_set_mp,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).container_map == pre_u.container_map.insert(ctn_ptr, ContainerU {
                lock_state: post.ctn_mp.spec_index(ctn_ptr).lock_state_u(), lock_process_owner: post.ctn_mp.spec_index(ctn_ptr).lock_process_owner_u(), ..pre_u.container_map.spec_index(ctn_ptr)
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(ctn_ptr, ContainerU {
        lock_state: post.ctn_mp.spec_index(ctn_ptr).lock_state_u(), lock_process_owner: post.ctn_mp.spec_index(ctn_ptr).lock_process_owner_u(), ..pre_u.container_map.spec_index(ctn_ptr)
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); } });
}

/// Changing only the lock mode and syscall progress of thread `thrd_ptr` projects to that thread taking its new lock
/// mode and progress.
pub proof fn kernel_thread_lock_and_progress_changed_implies_u_thread_map(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).thread_map == pre_u.thread_map.insert(thrd_ptr, ThreadU {
                lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thread_map.spec_index(thrd_ptr)
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(thrd_ptr, ThreadU {
        lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thread_map.spec_index(thrd_ptr)
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); kernel_thread_projection_at(post, t); } });
}
} // verus!
