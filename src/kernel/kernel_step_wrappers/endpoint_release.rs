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
        *after == (KernelK { ctn_mp: after.ctn_mp, thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            edp_descriptors: after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
            syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        before.edp_mp.dom().contains(edp_ptr),
        before.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        before.edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == set![(thrd_ptr, index)],
        before.edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        after.edp_mp.dom() == before.edp_mp.dom().remove(edp_ptr),
        forall|e: RwLockEndpointPtr| #![trigger after.edp_mp.spec_index(e)] after.edp_mp.dom().contains(e) ==> after.edp_mp.spec_index(e) == before.edp_mp.spec_index(e),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)]
            before.ctn_mp.dom().contains(c) ==> {
                let a = before.ctn_mp.spec_index(c);
                let b = after.ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == before.edp_mp.spec_index(edp_ptr).view().owning_ctn {
                        ContainerGhost { owned_edps: Ghost(a.view_ghost().owned_edps.view().remove(edp_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& after.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                    == before.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int + if a.view().owned_pgs.view().contains(edp_ptr) { 1int } else { 0int }
            },
    ensures
        kernel_u_endpoint_released(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), thrd_ptr, index as int),
        ({
            let thread = before.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            kernel_k_to_kernel_u(*before).thrd_mp[thrd_ptr] == (ThreadU {
                lock_state: thread.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee, owning_ctn: t.owning_ctn, owning_prc: t.owning_prc,
                last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g, edp_descriptors: t.edp_descriptors.view(),
                blocking_edp_ptr: t.blocking_edp_ptr, ipc_payload: t.ipc_payload, pager_edp_idx: t.pager_edp_idx, pending_ret: t.pending_ret,
                regs: match t.state { ThreadState::RUNNING { cpu_id } => if before.cpu_op.view().view()[cpu_id as int] is User { before.cpu_regs.view().view()[cpu_id as int] } else { before.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                fp: if t.uses_fp && !(t.state is KILLED) && !(t.state is ZOMBIE) { Some(match t.state { ThreadState::RUNNING { cpu_id } => before.cpu_fp.view().view().spec_index(cpu_id as int), _ => t.fp_area.view() }) } else { None },
                syscall_progress: t.syscall_progress.view(), being_killed: thread.being_killed(),
            })
        }),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thrd_mp == pre.thrd_mp.insert(thrd_ptr, ThreadU {
                edp_descriptors: pre.thrd_mp[thrd_ptr].edp_descriptors.update(index as int, None),
                syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre.thrd_mp[thrd_ptr]
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_endpoint_projection_at(before, edp_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let endpoint = pre.edp_mp[edp_ptr];
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU {
        edp_descriptors: pre.thrd_mp[thrd_ptr].edp_descriptors.update(index as int, None),
        syscall_progress: after.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre.thrd_mp[thrd_ptr]
    }), t => {
        if t != thrd_ptr && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); }
        else if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
    assert_maps_equal!(post.edp_mp, pre.edp_mp.remove(edp_ptr), e => {
        if after.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
    });
    assert_maps_equal!(post.ctn_mp, Map::new(pre.ctn_mp.dom(), |c: RwLockContainerPtr| {
        let container = pre.ctn_mp[c];
        ContainerU {
            owned_edps: if c == endpoint.owning_ctn { container.owned_edps.remove(edp_ptr) } else { container.owned_edps },
            quota_4k: if container.owned_pgs.contains(edp_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    }), c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    reveal(kernel_u_endpoint_released);
}

/// Releasing the endpoint held only at descriptor `index`, the lowest holding an endpoint, of the write-held killed thread
/// `thrd_ptr` projects to `kernel_u_killed_thread_last_descriptor_released`, a killed-thread reclaim step, changes the projection, and changes no thread outside
/// `thrd_ptr`'s container.
pub proof fn kernel_killed_thread_last_descriptor_released_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx, killer_prc_ptr: Option<RwLockProcessPtr>)
    requires
        before.inv(),
        page_ptr_valid(edp_ptr),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd;
            current is Some && before.thrd_mp.dom().contains(current->Some_0) && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view() is Some
                && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc
        }),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& before.prc_mp.dom().contains(killer_prc_ptr)
            &&& before.ctn_mp.dom().contains(before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& before.thrd_mp.dom().contains(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            &&& before.prc_mp.spec_index(killer_prc_ptr).wlocked_by_thread(cpu_id)
        },
        if killer_prc_ptr is Some && before.ctn_mp.spec_index(before.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr) {
            let killer_prc_ptr = killer_prc_ptr->Some_0;
            let a = before.prc_mp.spec_index(killer_prc_ptr);
            let b = after.prc_mp.spec_index(killer_prc_ptr);
            &&& after.prc_mp.unchanged_except(&before.prc_mp, killer_prc_ptr)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + 1) as usize, ..a.view() })
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost() == a.view_ghost()
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
        } else { after.prc_mp == before.prc_mp },
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        *after == (KernelK { prc_mp: after.prc_mp, ctn_mp: after.ctn_mp, thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED || before.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        before.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().len() == MAX_NUM_ENDPOINT_DESCRIPTORS,
        before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        forall|j: int| #![trigger before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < index ==> before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        before.edp_mp.dom().contains(edp_ptr),
        before.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        before.edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == set![(thrd_ptr, index)],
        before.edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        after.edp_mp.dom() == before.edp_mp.dom().remove(edp_ptr),
        forall|e: RwLockEndpointPtr| #![trigger after.edp_mp.spec_index(e)] after.edp_mp.dom().contains(e) ==> after.edp_mp.spec_index(e) == before.edp_mp.spec_index(e),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)]
            before.ctn_mp.dom().contains(c) ==> {
                let a = before.ctn_mp.spec_index(c);
                let b = after.ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == before.edp_mp.spec_index(edp_ptr).view().owning_ctn {
                        ContainerGhost { owned_edps: Ghost(a.view_ghost().owned_edps.view().remove(edp_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& after.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                    == before.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                        + if a.view().owned_pgs.view().contains(edp_ptr) && !(killer_prc_ptr is Some && before.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn == c) { 1int } else { 0int }
            },
    ensures
        kernel_u_killed_thread_last_descriptor_released(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id)
            || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_killed_thread_reclaim_within_container(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id, before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    endpoint_pages_wf_page_at(before.edp_mp, before.pg_arr, edp_ptr); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr); kernel_endpoint_projection_at(before, edp_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let thread = pre.thrd_mp[thrd_ptr];
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index as int, None), ..thread }), t => {
        if t != thrd_ptr && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); }
    });
    assert_sets_equal!(pre.thrd_mp.dom().filter(|t: RwLockThreadPtr| post.thrd_mp[t] != pre.thrd_mp[t]), set![thrd_ptr]);
    assert_sets_equal!(Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| post.thrd_mp[thrd_ptr].edp_descriptors[j] != thread.edp_descriptors[j]), set![index as int]);
    let to_killer_process = killer_prc_ptr is Some && before.ctn_mp.spec_index(before.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr);
    if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        container_process_wf_process_at(before.ctn_mp, before.prc_mp, killer_prc_ptr);
        kernel_inv_implies_container_allocator_4k_quota_bounded(before, before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn);
        container_process_quota_sums_bounded(before, before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, killer_prc_ptr);
        kernel_cpu_projection_at(before, cpu_id); kernel_process_projection_at(before, killer_prc_ptr); kernel_process_projection_at(after, killer_prc_ptr);
        kernel_thread_projection_at(before, before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
        kernel_container_projection_at(before, before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn);
        let endpoint = pre.edp_mp[edp_ptr];
        assert_maps_equal!(post.edp_mp, pre.edp_mp.remove(edp_ptr), e => {
            if after.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
        });
        assert_maps_equal!(post.ctn_mp, Map::new(pre.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = pre.ctn_mp[c];
            ContainerU { owned_edps: if c == endpoint.owning_ctn { container.owned_edps.remove(edp_ptr) } else { container.owned_edps }, ..container }
        }), c => {
            if before.ctn_mp.dom().contains(c) {
                kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
                reveal(container_owned_pages_wf); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
            }
        });
        assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(killer_prc_ptr, ProcessU { quota_4k: (pre.prc_mp[killer_prc_ptr].quota_4k + 1) as usize, ..pre.prc_mp[killer_prc_ptr] }), p => {
            if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); }
        });
        kernel_cpu_array_unchanged_implies_u_cpu_array(before, after);
        assert(kernel_u_endpoint_released_refunding_killer_process(pre, post, thrd_ptr, index as int, cpu_id)) by { reveal(kernel_u_endpoint_released_refunding_killer_process); };
        assert(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(pre, post, cpu_id)) by { reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); };
    } else {
        kernel_endpoint_released_implies_u_step(before, after, thrd_ptr, edp_ptr, index);
        assert(kernel_u_killed_thread_last_descriptor_released(pre, post, cpu_id)) by { reveal(kernel_u_killed_thread_last_descriptor_released); };
    }
    assert(kernel_u_killed_thread_reclaim_step(pre, post, cpu_id)) by {
        reveal(kernel_u_killed_thread_reclaim_step);
        kernel_cpu_projection_at(before, cpu_id);
        let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd;
        if current is Some && before.thrd_mp.dom().contains(current->Some_0) {
            kernel_thread_projection_at(before, current->Some_0);
        }
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            kernel_process_projection_at(before, killer_prc_ptr);
            let owner = before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn;
            kernel_container_projection_at(before, owner);
            kernel_container_projection_at(after, owner);
        }
    };
    reveal(kernel_u_killed_thread_reclaim_within_container);
}
}
