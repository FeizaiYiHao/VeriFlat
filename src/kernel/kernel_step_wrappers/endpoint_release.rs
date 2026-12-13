use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal};
use crate::*;

verus! {
/// Releasing the unlocked, unqueued endpoint `edp_ptr` held only at descriptor `index` of `thrd_ptr` clears the
/// descriptor, records the thread's new progress, removes the endpoint from the endpoint map and its owner's endpoint set,
/// and returns one 4K quota to the container owning the endpoint's page; it projects to `kernel_u_endpoint_released`.
pub proof fn kernel_endpoint_released_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx)
    requires
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        *after == (KernelK { ctn_mp: after.ctn_mp, thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()[index as int] == Some(edp_ptr),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            endpoint_descriptors: after.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors,
            syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view() == before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().update(index as int, None),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        before.ep_mp.dom().contains(edp_ptr),
        before.ep_mp.spec_index(edp_ptr).locking_thread() is None,
        before.ep_mp.spec_index(edp_ptr).view().owning_threads.view() == set![(thrd_ptr, index)],
        before.ep_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        after.ep_mp.dom() == before.ep_mp.dom().remove(edp_ptr),
        forall|e: RwLockEndpointPtr| #![trigger after.ep_mp.spec_index(e)] after.ep_mp.dom().contains(e) ==> after.ep_mp.spec_index(e) == before.ep_mp.spec_index(e),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)]
            before.ctn_mp.dom().contains(c) ==> {
                let a = before.ctn_mp.spec_index(c);
                let b = after.ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == before.ep_mp.spec_index(edp_ptr).view().owning_container {
                        ContainerGhost { owned_endpoints: Ghost(a.view_ghost().owned_endpoints.view().remove(edp_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& after.allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int
                    == before.allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int + if a.view().owned_pages.view().contains(edp_ptr) { 1int } else { 0int }
            },
    ensures
        kernel_u_endpoint_released(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), thrd_ptr, index as int),
        ({
            let thread = before.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            kernel_k_to_kernel_u(*before).thread_map[thrd_ptr] == (ThreadU {
                lock_state: thread.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee, owning_container: t.owning_container, owning_proc: t.owning_proc,
                last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g, endpoint_descriptors: t.endpoint_descriptors.view(),
                blocking_endpoint_ptr: t.blocking_endpoint_ptr, ipc_payload: t.ipc_payload, pager_endpoint_index: t.pager_endpoint_index, error_code: t.error_code,
                regs: match t.state { ThreadState::RUNNING { cpu_id } => if before.cpu_op.view().view()[cpu_id as int] is User { before.cpu_regs.view().view()[cpu_id as int] } else { before.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                syscall_progress: t.syscall_progress.view(), killed: thread.being_killed(),
            })
        }),
        kernel_k_to_kernel_u(*before).thread_map.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thread_map == pre.thread_map.insert(thrd_ptr, ThreadU {
                endpoint_descriptors: pre.thread_map[thrd_ptr].endpoint_descriptors.update(index as int, None),
                syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre.thread_map[thrd_ptr]
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_endpoint_projection_at(before, edp_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let endpoint = pre.endpoint_map[edp_ptr];
    assert_maps_equal!(post.thread_map, pre.thread_map.insert(thrd_ptr, ThreadU {
        endpoint_descriptors: pre.thread_map[thrd_ptr].endpoint_descriptors.update(index as int, None),
        syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre.thread_map[thrd_ptr]
    }), t => { if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } });
    assert_maps_equal!(post.endpoint_map, pre.endpoint_map.remove(edp_ptr), e => {
        if after.ep_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
    });
    assert_maps_equal!(post.container_map, Map::new(pre.container_map.dom(), |c: RwLockContainerPtr| {
        let container = pre.container_map[c];
        ContainerU {
            owned_endpoints: if c == endpoint.owning_container { container.owned_endpoints.remove(edp_ptr) } else { container.owned_endpoints },
            quota_4k: if container.owned_pages.contains(edp_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    }), c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    reveal(kernel_u_endpoint_released);
}

/// Releasing the endpoint held only at descriptor `index`, the lowest holding an endpoint, of the write-held killed thread
/// `thrd_ptr` projects to `kernel_u_killed_thread_last_descriptor_released`, changes the projection, and changes no thread outside
/// `thrd_ptr`'s container.
pub proof fn kernel_killed_thread_last_descriptor_released_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx, refund_prc: Option<RwLockProcessPtr>)
    requires
        before.inv(),
        page_ptr_valid(edp_ptr),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread;
            current is Some && before.thrd_mp.dom().contains(current->Some_0) && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view() is Some
                && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> before.cpu_arr.spec_index(cpu_id).view().view().view().current_process is Some && refund_prc == before.cpu_arr.spec_index(cpu_id).view().view().view().current_process
        }),
        refund_prc matches Some(caller) ==> {
            &&& before.prc_mp.dom().contains(caller)
            &&& before.ctn_mp.dom().contains(before.prc_mp.spec_index(caller).view_rodata().view().owning_container)
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(caller)
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread is Some
            &&& before.thrd_mp.dom().contains(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0)
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().syscall_progress.view() is Some
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            &&& before.prc_mp.spec_index(caller).wlocked_by_thread(cpu_id)
        },
        if refund_prc is Some && before.ctn_mp.spec_index(before.prc_mp.spec_index(refund_prc->Some_0).view_rodata().view().owning_container).view().owned_pages.view().contains(edp_ptr) {
            let caller = refund_prc->Some_0;
            let a = before.prc_mp.spec_index(caller);
            let b = after.prc_mp.spec_index(caller);
            &&& after.prc_mp.unchanged_except(&before.prc_mp, caller)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + 1) as usize, ..a.view() })
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost() == a.view_ghost()
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
        } else { after.prc_mp == before.prc_mp },
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        *after == (KernelK { prc_mp: after.prc_mp, ctn_mp: after.ctn_mp, thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        before.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().len() == MAX_NUM_ENDPOINT_DESCRIPTORS,
        before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()[index as int] == Some(edp_ptr),
        forall|j: int| #![trigger before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()[j]]
            0 <= j < index ==> before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()[j] is None,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { endpoint_descriptors: after.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view() == before.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().update(index as int, None),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        before.ep_mp.dom().contains(edp_ptr),
        before.ep_mp.spec_index(edp_ptr).locking_thread() is None,
        before.ep_mp.spec_index(edp_ptr).view().owning_threads.view() == set![(thrd_ptr, index)],
        before.ep_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        after.ep_mp.dom() == before.ep_mp.dom().remove(edp_ptr),
        forall|e: RwLockEndpointPtr| #![trigger after.ep_mp.spec_index(e)] after.ep_mp.dom().contains(e) ==> after.ep_mp.spec_index(e) == before.ep_mp.spec_index(e),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)]
            before.ctn_mp.dom().contains(c) ==> {
                let a = before.ctn_mp.spec_index(c);
                let b = after.ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == before.ep_mp.spec_index(edp_ptr).view().owning_container {
                        ContainerGhost { owned_endpoints: Ghost(a.view_ghost().owned_endpoints.view().remove(edp_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& after.allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int
                    == before.allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int + if a.view().owned_pages.view().contains(edp_ptr) && !(refund_prc is Some && before.prc_mp.spec_index(refund_prc->Some_0).view_rodata().view().owning_container == c) { 1int } else { 0int }
            },
    ensures
        kernel_u_killed_thread_reclaim_step(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_killed_thread_last_descriptor_released(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id)
            || kernel_u_killed_endpoint_released_to_process(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            forall|t: RwLockThreadPtr| #![trigger pre.thread_map[t]]
                pre.thread_map.dom().contains(t) && (!post.thread_map.dom().contains(t) || post.thread_map[t] != pre.thread_map[t]) ==> pre.thread_map[t].owning_container == before.thrd_mp.spec_index(thrd_ptr).view().owning_container
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    endpoint_pages_wf_page_at(before.ep_mp, before.pg_arr, edp_ptr);
    let to_process = refund_prc is Some && before.ctn_mp.spec_index(before.prc_mp.spec_index(refund_prc->Some_0).view_rodata().view().owning_container).view().owned_pages.view().contains(edp_ptr);
    if to_process {
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
        let caller = refund_prc->Some_0;
        container_process_wf_process_at(before.ctn_mp, before.prc_mp, caller);
        kernel_inv_implies_container_allocator_4k_quota_bounded(before, before.prc_mp.spec_index(caller).view_rodata().view().owning_container);
        container_process_quota_sums_bounded(before, before.prc_mp.spec_index(caller).view_rodata().view().owning_container, caller);
        kernel_cpu_projection_at(before, cpu_id); kernel_process_projection_at(before, caller); kernel_process_projection_at(after, caller);
        kernel_thread_projection_at(before, before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0);
        kernel_container_projection_at(before, before.prc_mp.spec_index(caller).view_rodata().view().owning_container);
        kernel_thread_projection_at(before, thrd_ptr); kernel_endpoint_projection_at(before, edp_ptr);
        let pre = kernel_k_to_kernel_u(*before);
        let post = kernel_k_to_kernel_u(*after);
        let endpoint = pre.endpoint_map[edp_ptr];
        assert_maps_equal!(post.thread_map, pre.thread_map.insert(thrd_ptr, ThreadU { endpoint_descriptors: pre.thread_map[thrd_ptr].endpoint_descriptors.update(index as int, None), ..pre.thread_map[thrd_ptr] }), t => {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        });
        assert_maps_equal!(post.endpoint_map, pre.endpoint_map.remove(edp_ptr), e => {
            if after.ep_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
        });
        assert_maps_equal!(post.container_map, Map::new(pre.container_map.dom(), |c: RwLockContainerPtr| {
            let container = pre.container_map[c];
            ContainerU { owned_endpoints: if c == endpoint.owning_container { container.owned_endpoints.remove(edp_ptr) } else { container.owned_endpoints }, ..container }
        }), c => {
            if before.ctn_mp.dom().contains(c) {
                kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
                reveal(container_owned_pages_wf); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
            }
        });
        assert_maps_equal!(post.process_map, pre.process_map.insert(caller, ProcessU { quota_4k: (pre.process_map[caller].quota_4k + 1) as usize, ..pre.process_map[caller] }), p => {
            if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); }
        });
        kernel_cpu_array_unchanged_implies_u_cpu_array(before, after);
        assert(kernel_u_endpoint_released_to_process(pre, post, thrd_ptr, index as int, cpu_id)) by { reveal(kernel_u_endpoint_released_to_process); };
    } else { kernel_endpoint_released_implies_u_step(before, after, thrd_ptr, edp_ptr, index); }
    kernel_thread_projection_at(after, thrd_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let thread = pre.thread_map[thrd_ptr];
    assert_sets_equal!(pre.thread_map.dom().filter(|t: RwLockThreadPtr| post.thread_map[t] != pre.thread_map[t]), set![thrd_ptr]);
    assert_sets_equal!(Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| post.thread_map[thrd_ptr].endpoint_descriptors[j] != thread.endpoint_descriptors[j]), set![index as int]);
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_killed_endpoint_released_to_process);
    assert(kernel_u_killed_thread_reclaim_step(pre, post, cpu_id)) by {
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before);
        kernel_cpu_projection_at(before, cpu_id);
        let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thread;
        if current is Some && before.thrd_mp.dom().contains(current->Some_0) {
            kernel_thread_projection_at(before, current->Some_0);
        }
        if let Some(caller) = refund_prc {
            kernel_process_projection_at(before, caller);
            let owner = before.prc_mp.spec_index(caller).view_rodata().view().owning_container;
            kernel_container_projection_at(before, owner);
            kernel_container_projection_at(after, owner);
        }
    };
}
}
