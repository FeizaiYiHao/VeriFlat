use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn thread_exit_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let prc_ptr = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    match label {
        StepLabel::ThreadExitDescriptorDropped | StepLabel::ThreadExitEndpointReleased =>
            StepChoice::Thread(thread_exit_least_member_from(old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]), 0)),
        StepLabel::ThreadExitCallerWoken => StepChoice::Thread(thread_exit_least_member_from(
            old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED), 0)),
        StepLabel::ThreadExitCallerTakenOver => StepChoice::Thread(thread_exit_least_member_from(
            old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is DANGLING && new_u.thrd_mp[t].state is KILLED), 0)),
        StepLabel::ThreadExitDanglingReclaimed => StepChoice::Thread(thread_exit_least_member_from(old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom()), 0)),
        StepLabel::ThreadExitTableHidden => StepChoice::Held(new_u.prc_mp[prc_ptr].pt != old_u.prc_mp[prc_ptr].pt),
        StepLabel::ThreadExitRefund => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn thread_exit_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// The container clause of the killed-thread reclaim alternative of `thread_exit_middle_step`, as that step states it:
/// every thread the step changes or removes belongs to the exiting thread's container.
pub open spec fn thread_exit_reclaim_in_container(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn)
}

/// The least member of `s` at or above `from`, or `usize::MAX` when `s` has none below it: the thread a reclaim step takes,
/// which the step names only as the single member of a set.
pub open spec fn thread_exit_least_member_from(s: Set<usize>, from: int) -> usize
    decreases usize::MAX - from,
{ if from < 0 || from >= usize::MAX || s.contains(from as usize) { from as usize } else { thread_exit_least_member_from(s, from + 1) } }

/// No member of `s` lies at or above `from` and below `thread_exit_least_member_from(s, from)`, which is a member of `s` unless
/// `s` has no member at or above `from`.
pub proof fn thread_exit_least_member_from_implies_no_smaller_member(s: Set<usize>, from: int)
    requires 0 <= from <= usize::MAX,
    ensures
        forall|y: usize| #![trigger s.contains(y)] from <= y < thread_exit_least_member_from(s, from) ==> !s.contains(y),
        !s.contains(thread_exit_least_member_from(s, from)) ==> forall|y: usize| #![trigger s.contains(y)] from <= y ==> !s.contains(y),
    decreases usize::MAX - from,
{ if from < usize::MAX && !s.contains(from as usize) { thread_exit_least_member_from_implies_no_smaller_member(s, from + 1); } }

/// The least key at or above `from` that the page table `o` keys and `n` no longer does, or `usize::MAX` when there is none
/// below it.
pub open spec fn thread_exit_least_dropped_key_from(o: PageTableU, n: PageTableU, from: int) -> VAddr
    decreases usize::MAX - from,
{ if from < 0 || from >= usize::MAX || pagetable_key_dropped(o, n, from as VAddr) { from as VAddr } else { thread_exit_least_dropped_key_from(o, n, from + 1) } }

/// When `thread_exit_least_dropped_key_from(o, n, from)` is not dropped, `n` keeps every key of `o` at or above `from`.
pub proof fn undropped_least_key_implies_no_dropped_key(o: PageTableU, n: PageTableU, from: int)
    requires 0 <= from <= usize::MAX,
    ensures
        !pagetable_key_dropped(o, n, thread_exit_least_dropped_key_from(o, n, from)) ==> {
            &&& forall|va: VAddr| #![trigger o.mapping_4k.dom().contains(va)] from <= va && o.mapping_4k.dom().contains(va) ==> n.mapping_4k.dom().contains(va)
            &&& forall|va: VAddr| #![trigger o.mapping_2m.dom().contains(va)] from <= va && o.mapping_2m.dom().contains(va) ==> n.mapping_2m.dom().contains(va)
            &&& forall|va: VAddr| #![trigger o.mapping_1g.dom().contains(va)] from <= va && o.mapping_1g.dom().contains(va) ==> n.mapping_1g.dom().contains(va)
            &&& forall|w: WindowVa| #![trigger o.pt_window_locks.dom().contains(w)]
                from <= w.va && o.pt_window_locks.dom().contains(w) ==> n.pt_window_locks.dom().contains(w)
        },
    decreases usize::MAX - from,
{ if from < usize::MAX && !pagetable_key_dropped(o, n, from as VAddr) { undropped_least_key_implies_no_dropped_key(o, n, from + 1); } }

/// The first descriptor at or after `from` that holds an endpoint, or `MAX_NUM_ENDPOINT_DESCRIPTORS` when none does.
pub open spec fn thread_exit_first_held_descriptor(descs: Seq<Option<RwLockEndpointPtr>>, from: int) -> int
    decreases MAX_NUM_ENDPOINT_DESCRIPTORS - from,
{ if from < 0 || from >= MAX_NUM_ENDPOINT_DESCRIPTORS || descs[from] is Some { from } else { thread_exit_first_held_descriptor(descs, from + 1) } }

/// Every descriptor from `from` up to `thread_exit_first_held_descriptor(descs, from)` is empty, and that descriptor holds an
/// endpoint unless it is past the last one.
pub proof fn thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(descs: Seq<Option<RwLockEndpointPtr>>, from: int)
    requires 0 <= from <= MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures
        from <= thread_exit_first_held_descriptor(descs, from) <= MAX_NUM_ENDPOINT_DESCRIPTORS,
        thread_exit_first_held_descriptor(descs, from) < MAX_NUM_ENDPOINT_DESCRIPTORS ==> descs[thread_exit_first_held_descriptor(descs, from)] is Some,
        forall|j: int| #![trigger descs[j]] from <= j < thread_exit_first_held_descriptor(descs, from) ==> descs[j] is None,
    decreases MAX_NUM_ENDPOINT_DESCRIPTORS - from,
{ if from < MAX_NUM_ENDPOINT_DESCRIPTORS && descs[from] is None { thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(descs, from + 1); } }

/// The view `v` after its thread `t` becomes `thread`, which clears descriptor `index`, and the endpoint there, still held
/// elsewhere, drops that reference.
pub open spec fn thread_exit_descriptor_dropped_view(v: DomainView, t: RwLockThreadPtr, index: int, thread: ThreadU) -> DomainView {
    let ep_ptr = v.threads[t].edp_descriptors[index]->Some_0;
    let endpoint = v.held_endpoints[t][index]->Some_0;
    let new_ep = EndpointU { owning_thrds: endpoint.owning_thrds.remove((t, index as EndpointIdx)), ..endpoint };
    let threads = v.threads.insert(t, thread);
    DomainView {
        threads,
        endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t2: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if threads[t2].edp_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else if threads[t2].edp_descriptors[i] is None { None } else { v.held_endpoints[t2][i] })),
        ..v
    }
}

/// A thread `t` of `b` clearing its descriptor `index` while the endpoint there drops that reference gives the view
/// `thread_exit_descriptor_dropped_view`.
pub proof fn thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u: KernelU, n: KernelU, b: RwLockContainerPtr, t: RwLockThreadPtr, index: int,
    thread: ThreadU)
    requires
        u.thrd_mp.dom().contains(t), in_domain(u, b, u.thrd_mp[t].owning_ctn),
        0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS, u.thrd_mp[t].edp_descriptors[index] is Some, u.edp_mp.dom().contains(u.thrd_mp[t].edp_descriptors[index]->Some_0),
        index < u.thrd_mp[t].edp_descriptors.len(),
        thread.owning_ctn == u.thrd_mp[t].owning_ctn, thread.edp_descriptors == u.thrd_mp[t].edp_descriptors.update(index, None),
        n == (KernelU {
            thrd_mp: u.thrd_mp.insert(t, thread),
            edp_mp: u.edp_mp.insert(u.thrd_mp[t].edp_descriptors[index]->Some_0, EndpointU {
                owning_thrds: u.edp_mp[u.thrd_mp[t].edp_descriptors[index]->Some_0].owning_thrds.remove((t, index as EndpointIdx)),
                ..u.edp_mp[u.thrd_mp[t].edp_descriptors[index]->Some_0]
            }),
            ..u
        }),
    ensures domain_view(n, b) == thread_exit_descriptor_dropped_view(domain_view(u, b), t, index, thread),
{
    let w = domain_view(n, b);
    let p = thread_exit_descriptor_dropped_view(domain_view(u, b), t, index, thread);
    assert(w.threads =~= p.threads);
    assert(w.endpoints =~= p.endpoints);
    assert(w.held_endpoints.dom() =~= p.held_endpoints.dom());
    assert forall|t2: RwLockThreadPtr| #![trigger w.held_endpoints[t2]] w.held_endpoints.dom().contains(t2) implies w.held_endpoints[t2] =~= p.held_endpoints[t2] by {
        assert forall|i: int| #![trigger w.held_endpoints[t2][i]] 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS implies w.held_endpoints[t2][i] == p.held_endpoints[t2][i] by {
            assert(p.threads[t2] == n.thrd_mp[t2]);
        };
    };
    assert(w.held_endpoints =~= p.held_endpoints);
}

/// The view `v` after its thread `t` becomes `thread`, which clears descriptor `index`, holding the last reference of its
/// endpoint: the endpoint leaves its owner, and the container owning its page regains one 4K quota.
pub open spec fn thread_exit_endpoint_released_view(v: DomainView, t: RwLockThreadPtr, index: int, thread: ThreadU) -> DomainView {
    let ep_ptr = v.threads[t].edp_descriptors[index]->Some_0;
    let endpoint = v.held_endpoints[t][index]->Some_0;
    DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| {
            let container = v.containers[c];
            ContainerU {
                owned_edps: if c == endpoint.owning_ctn { container.owned_edps.remove(ep_ptr) } else { container.owned_edps },
                quota_4k: if container.owned_pgs.contains(ep_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
            }
        }),
        endpoints: v.endpoints.remove(ep_ptr),
        threads: v.threads.insert(t, thread),
        held_endpoints: v.held_endpoints.insert(t, v.held_endpoints[t].update(index, None)),
        ..v
    }
}

/// A thread `t` of `b` clearing its descriptor `index`, which holds the last reference of its endpoint, while the endpoint is
/// released gives the view `thread_exit_endpoint_released_view`: no other descriptor names the endpoint.
pub proof fn thread_exit_endpoint_released_implies_domain_view_is_released_view(u: KernelU, n: KernelU, b: RwLockContainerPtr, t: RwLockThreadPtr,
    index: int, thread: ThreadU)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b),
        u.thrd_mp.dom().contains(t), in_domain(u, b, u.thrd_mp[t].owning_ctn), 0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        index < u.thrd_mp[t].edp_descriptors.len(),
        thread.owning_ctn == u.thrd_mp[t].owning_ctn, thread.edp_descriptors == u.thrd_mp[t].edp_descriptors.update(index, None),
        kernel_u_endpoint_released(u, n, t, index), n.thrd_mp == u.thrd_mp.insert(t, thread),
    ensures domain_view(n, b) == thread_exit_endpoint_released_view(domain_view(u, b), t, index, thread),
{
    reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf);
    let ep_ptr = u.thrd_mp[t].edp_descriptors[index]->Some_0;
    let w = domain_view(n, b);
    let v = domain_view(u, b);
    let p = thread_exit_endpoint_released_view(v, t, index, thread);
    assert(w.containers =~= p.containers);
    assert(w.threads =~= p.threads);
    assert(w.endpoints =~= p.endpoints);
    assert(w.held_endpoints.dom() =~= p.held_endpoints.dom());
    assert forall|t2: RwLockThreadPtr| #![trigger w.held_endpoints[t2]] w.held_endpoints.dom().contains(t2) implies w.held_endpoints[t2] =~= p.held_endpoints[t2] by {
        assert forall|i: int| #![trigger w.held_endpoints[t2][i]] 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS implies w.held_endpoints[t2][i] == p.held_endpoints[t2][i] by {
            let k = i as EndpointIdx;
            if u.thrd_mp[t2].edp_descriptors[k as int] == Some(ep_ptr) { assert(u.edp_mp[ep_ptr].owning_thrds.contains((t2, k))); }
        };
    };
    assert(w.held_endpoints =~= p.held_endpoints);
}

/// Entering an exit on a cpu of `a` locks the cpu, its container, the running process and thread, and wakes or takes
/// over the caller the thread serves, which shares its container, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_enter_step_pre(old_u, cpu_id),
        thread_exit_enter_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// Equal views of `b` and the same exit entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the cpu, its
/// container, the running process and thread, and the caller the thread serves, which shares its container, all lie in `b`.
pub proof fn thread_exit_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_enter_step_pre(u1, cpu_id), thread_exit_enter_step(u1, n1, cpu_id),
        thread_exit_enter_step_pre(u2, cpu_id), thread_exit_enter_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitEnter, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitEnter, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitEnter, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let prc_ptr = cpu.current_prc->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let process = v.processes[prc_ptr];
        let thread = v.threads[thrd_ptr];
        let locked_containers = if process.depth == 0 {
            v.containers.insert(cpu.owning_ctn, ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: Some(LockOwnerId::Some(process.depth)), ..v.containers[cpu.owning_ctn]
            })
        } else { v.containers };
        let locked_threads = v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..thread });
        let (containers, threads) = match thread.caller {
            Some(caller_ptr) => {
                let caller = locked_threads[caller_ptr];
                let released = locked_threads.insert(thrd_ptr, ThreadU { caller: None, ..locked_threads[thrd_ptr] });
                let scheduler = locked_containers[caller.owning_ctn].run_queues;
                if caller.state is DANGLING {
                    (locked_containers, released.insert(caller_ptr, ThreadU {
                        state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller
                    }))
                } else {
                    (locked_containers.insert(caller.owning_ctn, ContainerU {
                        run_queues: scheduler.update(cpu_id as int, scheduler[cpu_id as int].push(caller_ptr)), ..locked_containers[caller.owning_ctn]
                    }), released.insert(caller_ptr, ThreadU {
                        state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
                    }))
                }
            },
            None => (locked_containers, locked_threads),
        };
        DomainView {
            containers,
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
            threads: threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..threads[thrd_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
}

/// A step that keeps every container's subtree, every process's owner and tables, every thread's owner and IPC-transit state, and
/// every endpoint's owner and queue, and only removes endpoints or endpoint holders, preserves isolation.
pub proof fn thread_exit_holders_shrunk_implies_isolated_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b),
        new_u.ctn_mp.dom() == old_u.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] old_u.ctn_mp.dom().contains(c) ==> new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set,
        new_u.prc_mp.dom() == old_u.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) ==> {
            &&& new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
            &&& new_u.prc_mp[p].pt == old_u.prc_mp[p].pt && new_u.prc_mp[p].it == old_u.prc_mp[p].it
        },
        new_u.thrd_mp.dom() == old_u.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> {
            &&& new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn
            &&& new_u.thrd_mp[t].state is IPC_TRANSIT ==> new_u.thrd_mp[t].state == old_u.thrd_mp[t].state
        },
        forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp.dom().contains(e) ==> {
            &&& old_u.edp_mp.dom().contains(e)
            &&& new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn && new_u.edp_mp[e].queue == old_u.edp_mp[e].queue
            &&& new_u.edp_mp[e].owning_thrds.subset_of(old_u.edp_mp[e].owning_thrds)
        },
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_endpoint_ownership_wf);
    assert(new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set && new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    assert forall|e: RwLockEndpointPtr, t1: RwLockThreadPtr, i1: EndpointIdx, t2: RwLockThreadPtr, i2: EndpointIdx|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t1, i1)), new_u.edp_mp[e].owning_thrds.contains((t2, i2))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t1, i1)) && new_u.edp_mp[e].owning_thrds.contains((t2, i2))
        && in_domain(new_u, a, new_u.thrd_mp[t1].owning_ctn) implies !in_domain(new_u, b, new_u.thrd_mp[t2].owning_ctn) by {
        assert(old_u.edp_mp[e].owning_thrds.contains((t1, i1)) && old_u.edp_mp[e].owning_thrds.contains((t2, i2)));
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.edp_mp[e].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.edp_mp[e].owning_ctn)
        } by { assert(old_u.edp_mp[e].owning_thrds.contains((t, i))); };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i)), new_u.edp_mp[e].queue[j]]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) && 0 <= j < new_u.edp_mp[e].queue.len() implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
        } by {
        assert(old_u.edp_mp[e].owning_thrds.contains((t, i)));
        assert(old_u.edp_mp[e].queue.contains(old_u.edp_mp[e].queue[j]));
    };
    assert forall|d: RwLockThreadPtr| #![trigger new_u.thrd_mp[d].state] new_u.thrd_mp.dom().contains(d) && new_u.thrd_mp[d].state is IPC_TRANSIT implies {
        let partner = new_u.thrd_mp[d].state->IPC_TRANSIT_partner;
        &&& new_u.thrd_mp.dom().contains(partner) && in_domain(new_u, a, new_u.thrd_mp[partner].owning_ctn) ==> !in_domain(new_u, b, new_u.thrd_mp[d].owning_ctn)
        &&& new_u.thrd_mp.dom().contains(partner) && in_domain(new_u, b, new_u.thrd_mp[partner].owning_ctn) ==> !in_domain(new_u, a, new_u.thrd_mp[d].owning_ctn)
    } by { assert(old_u.thrd_mp[d].state == new_u.thrd_mp[d].state); };
}

/// The step of `thread_exit_enter_step_lr` preserves isolation.
pub proof fn thread_exit_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_enter_step_pre(old_u, cpu_id),
        thread_exit_enter_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_enter_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reveal(thread_exit_enter_step);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    assert(old_u.thrd_mp[thrd_ptr].caller is Some ==> !(old_u.thrd_mp[old_u.thrd_mp[thrd_ptr].caller->Some_0].state is IPC_TRANSIT));
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
}

/// A refused exit on a cpu of `a` turns the running thread, of the cpu's container, into a zombie and idles the cpu, so it
/// leaves the view of `b` unchanged.
pub proof fn thread_exit_zombie_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_zombify_step_pre(old_u, cpu_id),
        thread_exit_zombify_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same refused exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn thread_exit_zombie_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_zombify_step_pre(u1, cpu_id), thread_exit_zombify_step(u1, n1, cpu_id),
        thread_exit_zombify_step_pre(u2, cpu_id), thread_exit_zombify_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitZombie, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitZombie, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitZombie, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, ..v.threads[thrd_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `thread_exit_zombie_step_lr` preserves isolation.
pub proof fn thread_exit_zombie_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_zombify_step_pre(old_u, cpu_id),
        thread_exit_zombify_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A killed thread of the exiting thread's container, in `a`, dropping a descriptor changes only that thread and an endpoint
/// that `b` neither owns nor holds, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_descriptor_dropped_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_reclaim_in_container(old_u, new_u, cpu_id),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != old_u.thrd_mp[t].edp_descriptors[j]);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same descriptor drop, taken by a cpu of `b` in both states for the same killed thread, give equal
/// views of `b` afterwards: the thread belongs to the exiting thread's container and drops its first held descriptor.
pub proof fn thread_exit_descriptor_dropped_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_reclaim_in_container(u1, n1, cpu_id), kernel_u_killed_thread_descriptor_dropped(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_reclaim_in_container(u2, n2, cpu_id), kernel_u_killed_thread_descriptor_dropped(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitDescriptorDropped, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitDescriptorDropped, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitDescriptorDropped, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let t = choice->Thread_0;
        let thread = v.threads[t];
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_descriptor_dropped_view(v, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread })
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitDescriptorDropped, u1, n1, cpu_id, b))) by {
        let changed = u1.thrd_mp.dom().filter(|t: RwLockThreadPtr| n1.thrd_mp[t] != u1.thrd_mp[t]);
        let t = thread_exit_least_member_from(changed, 0);
        reveal(kernel_u_killed_thread_descriptor_dropped); thread_exit_least_member_from_implies_no_smaller_member(changed, 0);
        if !changed.contains(t) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
        let thread = u1.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n1.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, 0);
        if !dropped.contains(index) { assert(dropped =~= Set::<int>::empty()); }
        if index >= thread.edp_descriptors.len() { assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u1, n1, b, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread });
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitDescriptorDropped, u2, n2, cpu_id, b))) by {
        let changed = u2.thrd_mp.dom().filter(|t: RwLockThreadPtr| n2.thrd_mp[t] != u2.thrd_mp[t]);
        let t = thread_exit_least_member_from(changed, 0);
        reveal(kernel_u_killed_thread_descriptor_dropped); thread_exit_least_member_from_implies_no_smaller_member(changed, 0);
        if !changed.contains(t) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
        let thread = u2.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, 0);
        if !dropped.contains(index) { assert(dropped =~= Set::<int>::empty()); }
        if index >= thread.edp_descriptors.len() { assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u2, n2, b, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread });
    };
}

/// The step of `thread_exit_descriptor_dropped_step_lr` preserves isolation.
pub proof fn thread_exit_descriptor_dropped_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != old_u.thrd_mp[t].edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.edp_mp.dom() =~= old_u.edp_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Waking the caller of a killed thread of the exiting thread's container changes only those two threads and their
/// container, all of `a`, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_caller_woken_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_reclaim_in_container(old_u, new_u, cpu_id),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_cpu_ownership_wf);
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED);
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same wake-up, taken by a cpu of `b` in both states for the same caller, give equal views of `b`
/// afterwards: the caller and the killed thread it called both belong to the exiting thread's container.
pub proof fn thread_exit_caller_woken_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_reclaim_in_container(u1, n1, cpu_id), kernel_u_killed_thread_caller_woken(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_reclaim_in_container(u2, n2, cpu_id), kernel_u_killed_thread_caller_woken(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitCallerWoken, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitCallerWoken, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitCallerWoken, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let caller_ptr = choice->Thread_0;
        let caller = v.threads[caller_ptr];
        let thrd_ptr = caller.callee->Some_0;
        let container = v.containers[caller.owning_ctn];
        DomainView {
            containers: v.containers.insert(caller.owning_ctn, ContainerU {
                run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..v.threads[thrd_ptr] }).insert(caller_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
            }),
            ..v
        }
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitCallerWoken, u1, n1, cpu_id, b))) by {
        let woken = u1.thrd_mp.dom().filter(|t: RwLockThreadPtr| u1.thrd_mp[t].state is WAITING_REPLY && n1.thrd_mp[t].state is SCHEDULED);
        let t = thread_exit_least_member_from(woken, 0);
        reveal(kernel_u_killed_thread_caller_woken); thread_exit_least_member_from_implies_no_smaller_member(woken, 0);
        if !woken.contains(t) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitCallerWoken, u2, n2, cpu_id, b))) by {
        let woken = u2.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t].state is WAITING_REPLY && n2.thrd_mp[t].state is SCHEDULED);
        let t = thread_exit_least_member_from(woken, 0);
        reveal(kernel_u_killed_thread_caller_woken); thread_exit_least_member_from_implies_no_smaller_member(woken, 0);
        if !woken.contains(t) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_caller_woken_step_lr` preserves isolation.
pub proof fn thread_exit_caller_woken_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_caller_woken);
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED);
    assert forall|t: RwLockThreadPtr| #![trigger woken.contains(t)] woken.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Taking over the dangling caller of a killed thread of the exiting thread's container changes only those two threads,
/// both of `a`, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_caller_taken_over_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_reclaim_in_container(old_u, new_u, cpu_id),
        kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_killed_thread_dangling_caller_taken_over); reveal(kernel_u_cpu_ownership_wf);
    let taken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is DANGLING && new_u.thrd_mp[t].state is KILLED);
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same takeover, taken by a cpu of `b` in both states for the same dangling caller, give equal views of
/// `b` afterwards: the caller and the killed thread it called both belong to the exiting thread's container.
pub proof fn thread_exit_caller_taken_over_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_reclaim_in_container(u1, n1, cpu_id), kernel_u_killed_thread_dangling_caller_taken_over(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_reclaim_in_container(u2, n2, cpu_id), kernel_u_killed_thread_dangling_caller_taken_over(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitCallerTakenOver, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitCallerTakenOver, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitCallerTakenOver, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let caller_ptr = choice->Thread_0;
        let caller = v.threads[caller_ptr];
        let thrd_ptr = caller.callee->Some_0;
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..v.threads[thrd_ptr] }).insert(caller_ptr, ThreadU {
                state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller
            }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitCallerTakenOver, u1, n1, cpu_id, b))) by {
        let taken = u1.thrd_mp.dom().filter(|t: RwLockThreadPtr| u1.thrd_mp[t].state is DANGLING && n1.thrd_mp[t].state is KILLED);
        let t = thread_exit_least_member_from(taken, 0);
        reveal(kernel_u_killed_thread_dangling_caller_taken_over); thread_exit_least_member_from_implies_no_smaller_member(taken, 0);
        if !taken.contains(t) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitCallerTakenOver, u2, n2, cpu_id, b))) by {
        let taken = u2.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t].state is DANGLING && n2.thrd_mp[t].state is KILLED);
        let t = thread_exit_least_member_from(taken, 0);
        reveal(kernel_u_killed_thread_dangling_caller_taken_over); thread_exit_least_member_from_implies_no_smaller_member(taken, 0);
        if !taken.contains(t) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_caller_taken_over_step_lr` preserves isolation.
pub proof fn thread_exit_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_dangling_caller_taken_over);
    let taken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is DANGLING && new_u.thrd_mp[t].state is KILLED);
    assert forall|t: RwLockThreadPtr| #![trigger taken.contains(t)] taken.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Reclaiming a killed dangling thread of the exiting thread's container removes a thread of `a` and refunds its page to
/// that container, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_dangling_reclaimed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_reclaim_in_container(old_u, new_u, cpu_id),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same reclaim, taken by a cpu of `b` in both states for the same dangling thread, give equal views of
/// `b` afterwards: the thread belongs to the exiting thread's container, and the view fixes which of its containers owns its page.
pub proof fn thread_exit_dangling_reclaimed_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_reclaim_in_container(u1, n1, cpu_id), kernel_u_dangling_thread_reclaimed(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_reclaim_in_container(u2, n2, cpu_id), kernel_u_dangling_thread_reclaimed(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitDanglingReclaimed, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitDanglingReclaimed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitDanglingReclaimed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let d = choice->Thread_0;
        let dangling = v.threads[d];
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| {
                let container = v.containers[c];
                ContainerU {
                    owned_thrds: if c == dangling.owning_ctn { container.owned_thrds.remove(d) } else { container.owned_thrds },
                    quota_4k: if container.owned_pgs.contains(d) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
                }
            }),
            threads: v.threads.remove(d), held_endpoints: v.held_endpoints.remove(d), ..v
        }
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitDanglingReclaimed, u1, n1, cpu_id, b))) by {
        let removed = u1.thrd_mp.dom().difference(n1.thrd_mp.dom());
        let t = thread_exit_least_member_from(removed, 0);
        reveal(kernel_u_dangling_thread_reclaimed); thread_exit_least_member_from_implies_no_smaller_member(removed, 0);
        if !removed.contains(t) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitDanglingReclaimed, u2, n2, cpu_id, b))) by {
        let removed = u2.thrd_mp.dom().difference(n2.thrd_mp.dom());
        let t = thread_exit_least_member_from(removed, 0);
        reveal(kernel_u_dangling_thread_reclaimed); thread_exit_least_member_from_implies_no_smaller_member(removed, 0);
        if !removed.contains(t) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_dangling_reclaimed_step_lr` preserves isolation. The reclaimed thread holds no endpoint in the
/// well-formed state after the step, and no rendezvous peer is the reclaimed thread.
pub proof fn thread_exit_dangling_reclaimed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        kernel_u_ownership_wf(new_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_endpoint_ownership_wf);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// A killed thread of the exiting thread's container, in `a`, releasing the last reference of an endpoint changes only that
/// thread and removes the endpoint, which `b` neither owns nor holds, refunding its page to the endpoint's owner, so it
/// leaves the view of `b` unchanged.
pub proof fn thread_exit_endpoint_released_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_reclaim_in_container(old_u, new_u, cpu_id),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_cpu_ownership_wf);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != old_u.thrd_mp[t].edp_descriptors[j]);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same endpoint release, taken by a cpu of `b` in both states for the same killed thread, give equal
/// views of `b` afterwards: the thread belongs to the exiting thread's container and releases its first held descriptor, the only
/// one naming its endpoint.
pub proof fn thread_exit_endpoint_released_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_reclaim_in_container(u1, n1, cpu_id), kernel_u_killed_thread_last_descriptor_released(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_reclaim_in_container(u2, n2, cpu_id), kernel_u_killed_thread_last_descriptor_released(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitEndpointReleased, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitEndpointReleased, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitEndpointReleased, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let t = choice->Thread_0;
        let thread = v.threads[t];
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_endpoint_released_view(v, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread })
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitEndpointReleased, u1, n1, cpu_id, b))) by {
        let changed = u1.thrd_mp.dom().filter(|t: RwLockThreadPtr| n1.thrd_mp[t] != u1.thrd_mp[t]);
        let t = thread_exit_least_member_from(changed, 0);
        reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); thread_exit_least_member_from_implies_no_smaller_member(changed, 0);
        if !changed.contains(t) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
        let thread = u1.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n1.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, 0);
        if !dropped.contains(index) { assert(dropped =~= Set::<int>::empty()); }
        if index >= thread.edp_descriptors.len() { assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_endpoint_released_implies_domain_view_is_released_view(u1, n1, b, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread });
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitEndpointReleased, u2, n2, cpu_id, b))) by {
        let changed = u2.thrd_mp.dom().filter(|t: RwLockThreadPtr| n2.thrd_mp[t] != u2.thrd_mp[t]);
        let t = thread_exit_least_member_from(changed, 0);
        reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); thread_exit_least_member_from_implies_no_smaller_member(changed, 0);
        if !changed.contains(t) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
        let thread = u2.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, 0);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, 0);
        if !dropped.contains(index) { assert(dropped =~= Set::<int>::empty()); }
        if index >= thread.edp_descriptors.len() { assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); }
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_endpoint_released_implies_domain_view_is_released_view(u2, n2, b, t, index, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread });
    };
}

/// The step of `thread_exit_endpoint_released_step_lr` preserves isolation: no thread waits on the released endpoint,
/// whose queue is empty, so no rendezvous peer's channel is gone.
pub proof fn thread_exit_endpoint_released_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != old_u.thrd_mp[t].edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Dropping a descriptor of the exiting thread on a cpu of `a` drops a reference to an endpoint that `b` neither owns
/// nor holds, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_drop_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_drop_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same descriptor drop, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// exiting thread drops its first held descriptor at or after its recorded position.
pub proof fn thread_exit_drop_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), kernel_u_ownership_wf(n1), kernel_u_ownership_wf(n2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_drop_step(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_drop_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitDrop, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitDrop, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitDrop, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, thread.syscall_progress->Some_0->ThreadExit_next as int);
        thread_exit_descriptor_dropped_view(v, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        })
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let thrd_ptr = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u1.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n1.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u1, n1, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let thrd_ptr = u2.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u2.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n2.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u2, n2, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
    };
}

/// The step of `thread_exit_drop_step_lr` preserves isolation.
pub proof fn thread_exit_drop_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_drop_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_drop_step); assert(old_u.thrd_mp.dom().contains(old_u.cpu_arr[cpu_id as int].current_thrd->Some_0)) by { reveal(thread_exit_drop_step_pre); };
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.edp_mp.dom() =~= old_u.edp_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
}

/// Releasing the last descriptor of an endpoint held by the exiting thread on a cpu of `a` removes an endpoint that `b`
/// neither owns nor holds, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    let thread = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let index = new_u.thrd_mp[thread].syscall_progress->Some_0->ThreadExit_next - 1;
    let ep_ptr = old_u.thrd_mp[thread].edp_descriptors[index]->Some_0;
    assert forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] old_u.ctn_mp.dom().contains(c) && in_domain(old_u, b, c) implies new_u.ctn_mp[c] == old_u.ctn_mp[c] by {
        if old_u.ctn_mp[c].owned_pgs.contains(ep_ptr) { reveal(kernel_u_object_page_owner_wf); }
    };
}

/// Equal views of `b` and the same endpoint release, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// exiting thread releases its first held descriptor at or after its recorded position, the only one naming its endpoint.
pub proof fn thread_exit_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), kernel_u_ownership_wf(n1), kernel_u_ownership_wf(n2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_drop_step_pre(u1, cpu_id), thread_exit_release_step(u1, n1, cpu_id),
        thread_exit_drop_step_pre(u2, cpu_id), thread_exit_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, thread.syscall_progress->Some_0->ThreadExit_next as int);
        thread_exit_endpoint_released_view(v, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        })
    };
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let thrd_ptr = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u1.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n1.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_endpoint_released_implies_domain_view_is_released_view(u1, n1, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let thrd_ptr = u2.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u2.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n2.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_endpoint_released_implies_domain_view_is_released_view(u2, n2, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
    };
}

/// The step of `thread_exit_release_step_lr` preserves isolation.
pub proof fn thread_exit_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_drop_step_pre(old_u, cpu_id),
        thread_exit_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf);
    assert(old_u.thrd_mp.dom().contains(old_u.cpu_arr[cpu_id as int].current_thrd->Some_0)) by { reveal(thread_exit_drop_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Locking the tables of the exiting thread's process on a cpu of `a` detaches only PCI functions that process owns and
/// clears only the DID of that process's IOMMU table, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_lock_table_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_lock_table_step_pre(old_u, cpu_id),
        thread_exit_lock_table_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf); }

/// Equal views of `b` and the same table locking, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn thread_exit_lock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_lock_table_step_pre(u1, cpu_id), thread_exit_lock_table_step(u1, n1, cpu_id),
        thread_exit_lock_table_step_pre(u2, cpu_id), thread_exit_lock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitLockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitLockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitLockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: false }), ..thread }),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.pt->Some_0 }), ..process
            }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_lock_table_step_lr` preserves isolation.
pub proof fn thread_exit_lock_table_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_lock_table_step_pre(old_u, cpu_id),
        thread_exit_lock_table_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Giving up the PCI functions of the exiting thread's process, a process of `a`, empties its array, detaches only functions in
/// that array, none of which a process of `b` holds, and changes root-table owners and the IOTLB, which no domain view contains.
pub proof fn thread_exit_unown_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_unown_functions_step_pre(old_u, cpu_id),
        thread_exit_unown_functions_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf);
    let prc_ptr = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    assert forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger old_u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)]
        old_u.prc_mp.dom().contains(q) && in_domain(old_u, b, old_u.prc_mp[q].owning_ctn) && old_u.prc_mp[q].pt is Some
            && old_u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)
        implies new_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == old_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] by {
        if old_u.prc_mp[prc_ptr].pt->Some_0.pci_functions.dom().contains(bdf) {
            assert(old_u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(prc_ptr));
        }
    };
}

/// Equal views of `b` and the same PCI release, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the exiting
/// thread's process empties its function array, and no other process holds a function of that array.
pub proof fn thread_exit_unown_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_unown_functions_step_pre(u1, cpu_id), thread_exit_unown_functions_step(u1, n1, cpu_id),
        thread_exit_unown_functions_step_pre(u2, cpu_id), thread_exit_unown_functions_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitUnown, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitUnown, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitUnown, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let prc_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_prc;
        let process = v.processes[prc_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                pt: Some(PageTableU { pci_functions: Map::empty(), ..process.pt->Some_0 }),
                it: match process.it {
                    Some(t) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, ..t }), None => None,
                },
                ..process
            }),
            pci_attached: v.pci_attached.insert(prc_ptr, Map::empty()), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step); reveal(kernel_u_cpu_ownership_wf);
        reveal(kernel_u_pci_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step); reveal(kernel_u_cpu_ownership_wf);
        reveal(kernel_u_pci_ownership_wf);
    };
}

/// The step of `thread_exit_unown_step_lr` preserves isolation: no mapping changes.
pub proof fn thread_exit_unown_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_unown_functions_step_pre(old_u, cpu_id),
        thread_exit_unown_functions_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Hiding a root entry on a cpu of `a` drops only mappings and window locks of the page table of the exiting thread's
/// process, a process of `a`.
pub proof fn thread_exit_table_hidden_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        process_pagetable_lowest_l4_hidden(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a root entry of the exiting thread's process's page table is hidden by a cpu of `b`, from its view `v`
/// before the step, whether the step changes the table (`choice`), and the L4 index whose keys it drops
/// (`thread_exit_table_hidden_post_view_inputs`).
#[verifier::opaque]
pub open spec fn thread_exit_table_hidden_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice, l4: L4Index) -> DomainView {
    let prc_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_prc;
    let process = v.processes[prc_ptr];
    let o = process.pt->Some_0;
    let hidden = PageTableU {
        mapping_4k: o.mapping_4k.restrict(o.mapping_4k.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)),
        mapping_2m: o.mapping_2m.restrict(o.mapping_2m.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)),
        mapping_1g: o.mapping_1g.restrict(o.mapping_1g.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)),
        pt_window_locks: o.pt_window_locks.restrict(o.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) != l4)), ..o
    };
    if choice->Held_0 { DomainView { processes: v.processes.insert(prc_ptr, ProcessU { pt: Some(hidden), ..process }), ..v } } else { v }
}

/// The L4 index whose keys a hiding step from `u` to `n` on a cpu of `b` drops: that of its least dropped key, or 0 when the step
/// leaves the table unchanged.
pub open spec fn thread_exit_table_hidden_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> L4Index {
    let prc_ptr = u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    let o = u.prc_mp[prc_ptr].pt;
    let hidden = n.prc_mp[prc_ptr].pt;
    if hidden != o { spec_v2l4index(thread_exit_least_dropped_key_from(o->Some_0, hidden->Some_0, 0)) } else { 0 }
}

/// A hiding step that changes the exiting thread's process's page table drops the least key it drops.
pub proof fn thread_exit_table_hidden_step_implies_least_key_dropped(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires process_pagetable_lowest_l4_hidden(u, n, u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
    ensures ({
        let prc_ptr = u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
        let o = u.prc_mp[prc_ptr].pt->Some_0;
        let hidden = n.prc_mp[prc_ptr].pt->Some_0;
        n.prc_mp[prc_ptr].pt != u.prc_mp[prc_ptr].pt ==> pagetable_key_dropped(o, hidden, thread_exit_least_dropped_key_from(o, hidden, 0))
    }),
{
    let prc_ptr = u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    let o = u.prc_mp[prc_ptr].pt->Some_0;
    let hidden = n.prc_mp[prc_ptr].pt->Some_0;
    reveal(process_pagetable_lowest_l4_hidden); undropped_least_key_implies_no_dropped_key(o, hidden, 0);
    if !pagetable_key_dropped(o, hidden, thread_exit_least_dropped_key_from(o, hidden, 0)) {
        assert(hidden.mapping_4k =~= o.mapping_4k && hidden.mapping_2m =~= o.mapping_2m && hidden.mapping_1g =~= o.mapping_1g);
        assert(hidden.pt_window_locks =~= o.pt_window_locks);
    }
}

/// The view of `b` after a hiding step taken by a cpu of `b` is `thread_exit_table_hidden_post_view` of its view before.
pub proof fn thread_exit_table_hidden_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_reclaim_step_pre(u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        process_pagetable_lowest_l4_hidden(u, n, u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
    ensures
        domain_view(n, b) == thread_exit_table_hidden_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::ThreadExitTableHidden, u, n, cpu_id, b),
            thread_exit_table_hidden_post_view_inputs(u, n, cpu_id, b)),
{
    let prc_ptr = u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    let o = u.prc_mp[prc_ptr].pt->Some_0;
    let hidden = n.prc_mp[prc_ptr].pt->Some_0;
    let l4 = thread_exit_table_hidden_post_view_inputs(u, n, cpu_id, b);
    if n.prc_mp[prc_ptr].pt != u.prc_mp[prc_ptr].pt {
        thread_exit_table_hidden_step_implies_least_key_dropped(u, n, cpu_id);
        assert(hidden.mapping_4k.dom() =~= o.mapping_4k.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)) by {
            reveal(process_pagetable_lowest_l4_hidden);
            assert forall|va: VAddr| #![trigger o.mapping_4k.dom().contains(va)] o.mapping_4k.dom().contains(va) && spec_v2l4index(va) != l4
                implies hidden.mapping_4k.dom().contains(va) by { if !hidden.mapping_4k.dom().contains(va) { assert(pagetable_key_dropped(o, hidden, va)); } };
        };
        assert(hidden.mapping_2m.dom() =~= o.mapping_2m.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)) by {
            reveal(process_pagetable_lowest_l4_hidden);
            assert forall|va: VAddr| #![trigger o.mapping_2m.dom().contains(va)] o.mapping_2m.dom().contains(va) && spec_v2l4index(va) != l4
                implies hidden.mapping_2m.dom().contains(va) by { if !hidden.mapping_2m.dom().contains(va) { assert(pagetable_key_dropped(o, hidden, va)); } };
        };
        assert(hidden.mapping_1g.dom() =~= o.mapping_1g.dom().filter(|va: VAddr| spec_v2l4index(va) != l4)) by {
            reveal(process_pagetable_lowest_l4_hidden);
            assert forall|va: VAddr| #![trigger o.mapping_1g.dom().contains(va)] o.mapping_1g.dom().contains(va) && spec_v2l4index(va) != l4
                implies hidden.mapping_1g.dom().contains(va) by { if !hidden.mapping_1g.dom().contains(va) { assert(pagetable_key_dropped(o, hidden, va)); } };
        };
        assert(hidden.pt_window_locks.dom() =~= o.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) != l4)) by {
            reveal(process_pagetable_lowest_l4_hidden);
            assert forall|w: WindowVa| #![trigger o.pt_window_locks.dom().contains(w)] o.pt_window_locks.dom().contains(w) && spec_v2l4index(w.va) != l4
                implies hidden.pt_window_locks.dom().contains(w) by {
                assert(WindowVa { va: w.va } == w);
                if !hidden.pt_window_locks.dom().contains(w) { assert(pagetable_key_dropped(o, hidden, w.va)); }
            };
        };
    }
    assert(domain_view(n, b) =~~= thread_exit_table_hidden_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::ThreadExitTableHidden, u, n, cpu_id, b), l4)) by {
        reveal(thread_exit_table_hidden_post_view); reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same hiding step, taken by a cpu of `b` in both states and changing the table in both or in neither,
/// give equal views of `b` afterwards: both drop the keys of the least L4 index of the table, which the view holds.
pub proof fn thread_exit_table_hidden_steps_from_equal_views_and_change_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_reclaim_step_pre(u1, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        process_pagetable_lowest_l4_hidden(u1, n1, u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
        thread_exit_reclaim_step_pre(u2, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        process_pagetable_lowest_l4_hidden(u2, n2, u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
        step_choice(StepLabel::ThreadExitTableHidden, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitTableHidden, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitTableHidden, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let thrd_ptr = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let prc_ptr = u1.thrd_mp[thrd_ptr].owning_prc;
    let o = u1.prc_mp[prc_ptr].pt->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u1, b).threads.dom().contains(thrd_ptr) && domain_view(u1, b).processes.dom().contains(prc_ptr)) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(thread_exit_reclaim_step_pre);
    };
    assert(domain_view(u2, b).threads[thrd_ptr] == domain_view(u1, b).threads[thrd_ptr] && domain_view(u2, b).processes[prc_ptr] == domain_view(u1, b).processes[prc_ptr]);
    assert(u2.thrd_mp[thrd_ptr] == u1.thrd_mp[thrd_ptr] && u2.prc_mp[prc_ptr] == u1.prc_mp[prc_ptr]);
    assert(thread_exit_table_hidden_post_view_inputs(u1, n1, cpu_id, b) == thread_exit_table_hidden_post_view_inputs(u2, n2, cpu_id, b)) by {
        if n1.prc_mp[prc_ptr].pt != u1.prc_mp[prc_ptr].pt {
            let a1 = thread_exit_least_dropped_key_from(o, n1.prc_mp[prc_ptr].pt->Some_0, 0);
            let a2 = thread_exit_least_dropped_key_from(o, n2.prc_mp[prc_ptr].pt->Some_0, 0);
            thread_exit_table_hidden_step_implies_least_key_dropped(u1, n1, cpu_id); thread_exit_table_hidden_step_implies_least_key_dropped(u2, n2, cpu_id);
            reveal(process_pagetable_lowest_l4_hidden);
            assert(pagetable_has_key(o, a1) && pagetable_has_key(o, a2));
        }
    };
    thread_exit_table_hidden_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b); thread_exit_table_hidden_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `thread_exit_table_hidden_step_lr` preserves isolation: the process's mappings only shrink.
pub proof fn thread_exit_table_hidden_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: false }),
        process_pagetable_lowest_l4_hidden(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// A reclaim TLB flush on a cpu of `a` read-locks the cpu set of a container of `a` and changes only cpu TLBs, which no
/// domain view contains.
pub proof fn thread_exit_tlb_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same reclaim TLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards: only
/// the cpu-set lock mode of the exiting thread's container changes in the view.
pub proof fn thread_exit_tlb_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_flush_step_pre(u1, cpu_id), current_process_tlb_flush_step(u1, n1, cpu_id),
        thread_exit_flush_step_pre(u2, cpu_id), current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitTlbFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitTlbFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitTlbFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
        let container = v.containers[ctn_ptr];
        DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
        reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_tlb_flush_step_lr` preserves isolation.
pub proof fn thread_exit_tlb_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the flush on a cpu of `a` changes only its running thread and the cpu-set lock mode of its container.
pub proof fn thread_exit_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_flush_step_pre(old_u, cpu_id),
        thread_exit_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same flush record, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn thread_exit_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_flush_step_pre(u1, cpu_id), thread_exit_record_flush_step(u1, n1, cpu_id),
        thread_exit_flush_step_pre(u2, cpu_id), thread_exit_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let container = v.containers[thread.owning_ctn];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: true }), ..thread }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_flushed_step_lr` preserves isolation.
pub proof fn thread_exit_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_flush_step_pre(old_u, cpu_id),
        thread_exit_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_record_flush_step); assert(old_u.thrd_mp.dom().contains(old_u.cpu_arr[cpu_id as int].current_thrd->Some_0)) by { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU reclaim leaf on a cpu of `a` removes one IOMMU mapping of the exiting thread's process, a process of `a`.
pub proof fn thread_exit_iommu_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        thread_exit_iommu_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same IOMMU reclaim leaf, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// removed mapping is the least IOVA of the exiting thread's process's IOMMU table, which the view holds.
pub proof fn thread_exit_iommu_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_reclaim_step_pre(u1, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }), thread_exit_iommu_leaf_step(u1, n1, cpu_id),
        thread_exit_reclaim_step_pre(u2, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }), thread_exit_iommu_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitIommuLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitIommuLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitIommuLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let prc_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_prc;
        let process = v.processes[prc_ptr];
        let iommu_table = process.it->Some_0;
        let least = thread_exit_least_member_from(iommu_table.mapping_4k.dom(), 0);
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                it: Some(PageTableU {
                    mapping_4k: iommu_table.mapping_4k.restrict(iommu_table.mapping_4k.dom().difference(Set::empty().insert(least))), ..iommu_table
                }),
                ..process
            }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let prc_ptr = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
        let dom = u1.prc_mp[prc_ptr].it->Some_0.mapping_4k.dom();
        let kept = n1.prc_mp[prc_ptr].it->Some_0.mapping_4k.dom();
        let removed = dom.difference(kept);
        let least = thread_exit_least_member_from(dom, 0);
        reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_least_member_from_implies_no_smaller_member(dom, 0);
        if !removed.contains(least) { assert(removed =~= Set::<VAddr>::empty()); }
        assert(removed =~= Set::<VAddr>::empty().insert(least));
        assert(kept =~= dom.difference(removed));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let prc_ptr = u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
        let dom = u2.prc_mp[prc_ptr].it->Some_0.mapping_4k.dom();
        let kept = n2.prc_mp[prc_ptr].it->Some_0.mapping_4k.dom();
        let removed = dom.difference(kept);
        let least = thread_exit_least_member_from(dom, 0);
        reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_least_member_from_implies_no_smaller_member(dom, 0);
        if !removed.contains(least) { assert(removed =~= Set::<VAddr>::empty()); }
        assert(removed =~= Set::<VAddr>::empty().insert(least));
        assert(kept =~= dom.difference(removed));
    };
}

/// The step of `thread_exit_iommu_leaf_step_lr` preserves isolation.
pub proof fn thread_exit_iommu_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        thread_exit_iommu_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Refunding 4K, 2M, or 1G quota on a cpu of `a` raises the quota of the exiting thread's container, which lies in `a`, or of an
/// ancestor of `a`, neither of which lies in `b`.
pub proof fn thread_exit_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        thread_exit_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(kernel_u_container_tree_wf);
}

/// Equal views of `b` and the same refund, taken by a cpu of `b` in both states and leaving the same quotas to the containers of `b`,
/// give equal views of `b` afterwards.
pub proof fn thread_exit_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_reclaim_step_pre(u1, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }), thread_exit_refund_step(u1, n1, cpu_id),
        thread_exit_reclaim_step_pre(u2, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }), thread_exit_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
            quota_4k: choice->Quotas_0[c].0, quota_2m: choice->Quotas_0[c].1, quota_1g: choice->Quotas_0[c].2, ..v.containers[c]
        }),
        ..v
    };
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::ThreadExitRefund, u1, n1, cpu_id, b))) by {
        reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased);
        reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::ThreadExitRefund, u2, n2, cpu_id, b))) by {
        reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased);
        reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_refund_step_lr` preserves isolation: it changes no mapping.
pub proof fn thread_exit_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_reclaim_step_pre(old_u, cpu_id, SyscallProgress::ThreadExitReclaim { flushed: true }),
        thread_exit_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Returning one size of quota on a cpu of `a` moves quota from the exiting thread and its process to their container,
/// all of `a`.
pub proof fn thread_exit_quota_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_return_quota_step_pre(old_u, cpu_id),
        thread_exit_return_quota_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same quota return, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the size
/// returned follows the exiting thread's recorded progress.
pub proof fn thread_exit_quota_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_return_quota_step_pre(u1, cpu_id), thread_exit_return_quota_step(u1, n1, cpu_id),
        thread_exit_return_quota_step_pre(u2, cpu_id), thread_exit_return_quota_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitQuota, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitQuota, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitQuota, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let container = v.containers[thread.owning_ctn];
        let progress = thread_exit_quota_progress_after(thread.syscall_progress->Some_0);
        DomainView {
            containers: v.containers.insert(thread.owning_ctn, match progress->Some_0->ThreadExitQuota_returned {
                PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k + thread.quota_4k) as usize, ..container },
                PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m + thread.quota_2m) as usize, ..container },
                PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g + thread.quota_1g) as usize, ..container },
            }),
            processes: v.processes.insert(thread.owning_prc, match progress->Some_0->ThreadExitQuota_returned {
                PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
                PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
                PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
            }),
            threads: v.threads.insert(thrd_ptr, match progress->Some_0->ThreadExitQuota_returned {
                PageSize::SZ4k => ThreadU { quota_4k: 0, syscall_progress: progress, ..thread },
                PageSize::SZ2m => ThreadU { quota_2m: 0, syscall_progress: progress, ..thread },
                PageSize::SZ1g => ThreadU { quota_1g: 0, syscall_progress: progress, ..thread },
            }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_quota_step_lr` preserves isolation.
pub proof fn thread_exit_quota_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_return_quota_step_pre(old_u, cpu_id),
        thread_exit_return_quota_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let thread = old_u.thrd_mp[thrd_ptr];
    assert(old_u.thrd_mp.dom().contains(thrd_ptr) && old_u.prc_mp.dom().contains(thread.owning_prc) && old_u.ctn_mp.dom().contains(thread.owning_ctn)) by { reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre); };
    assert(new_u.prc_mp.dom() =~= old_u.prc_mp.dom() && forall|q: RwLockProcessPtr| #![trigger new_u.prc_mp[q]] {
        &&& new_u.prc_mp[q].owning_ctn == old_u.prc_mp[q].owning_ctn
        &&& new_u.prc_mp[q].pt == old_u.prc_mp[q].pt
        &&& new_u.prc_mp[q].it == old_u.prc_mp[q].it
    }) by { reveal(thread_exit_return_quota_step); };
    assert(new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set && new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set) by { reveal(thread_exit_return_quota_step); };
    assert(domain_no_iommu_huge(new_u, a) && domain_no_iommu_huge(new_u, b));
    reveal(thread_exit_return_quota_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Unlocking the reclaimed tables on a cpu of `a` changes only the exiting thread and its process, both of `a`.
pub proof fn thread_exit_unlock_table_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_unlock_table_step_pre(old_u, cpu_id),
        thread_exit_unlock_table_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same table unlocking, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn thread_exit_unlock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_unlock_table_step_pre(u1, cpu_id), thread_exit_unlock_table_step(u1, n1, cpu_id),
        thread_exit_unlock_table_step_pre(u2, cpu_id), thread_exit_unlock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitUnlockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitUnlockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitUnlockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitTablesEmptied), ..thread }),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.pt->Some_0 }),
                it: match process.it { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None }, ..process
            }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_unlock_table_step_lr` preserves isolation.
pub proof fn thread_exit_unlock_table_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_unlock_table_step_pre(old_u, cpu_id),
        thread_exit_unlock_table_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The exiting last thread on a cpu of `a` write-locking its container's PCID allocator changes only that lock of a
/// container of `a`, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_lock_pcid_allocator_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_lock_pcid_allocator_step_pre(old_u, cpu_id),
        thread_exit_lock_pcid_allocator_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_lock_pcid_allocator_step_pre); reveal(thread_exit_lock_pcid_allocator_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same PCID allocator locking, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn thread_exit_lock_pcid_allocator_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_lock_pcid_allocator_step_pre(u1, cpu_id), thread_exit_lock_pcid_allocator_step(u1, n1, cpu_id),
        thread_exit_lock_pcid_allocator_step_pre(u2, cpu_id), thread_exit_lock_pcid_allocator_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitLockPcidAllocator, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitLockPcidAllocator, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitLockPcidAllocator, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn_ptr = v.cpus[cpu_id as int]->Some_0.owning_ctn;
        DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { pcid_allc_lock: LockStateU::WriteLocked { writer: cpu_id }, ..v.containers[ctn_ptr] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(thread_exit_lock_pcid_allocator_step_pre); reveal(thread_exit_lock_pcid_allocator_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(thread_exit_lock_pcid_allocator_step_pre); reveal(thread_exit_lock_pcid_allocator_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `thread_exit_lock_pcid_allocator_step_lr` preserves isolation.
pub proof fn thread_exit_lock_pcid_allocator_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_lock_pcid_allocator_step_pre(old_u, cpu_id),
        thread_exit_lock_pcid_allocator_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_lock_pcid_allocator_step_pre); reveal(thread_exit_lock_pcid_allocator_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Finishing an exit on a cpu of `a` removes the exiting thread, changes its cpu, process, and container, and returns
/// its page to that container, all of `a`, so it leaves the view of `b` unchanged.
pub proof fn thread_exit_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id),
        thread_exit_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf); }

/// The view of `b` after an exit finish taken by a cpu of `b`, from its view `v` before the step.
#[verifier::opaque]
pub open spec fn thread_exit_finish_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let container = v.containers[cpu.owning_ctn];
    let pcid_allocator_lock = if v.processes[prc_ptr].owned_thrds.remove_value(thrd_ptr).len() == 0 { LockStateU::Unlocked } else { container.pcid_allc_lock };
    let released = if v.processes[prc_ptr].depth == 0 {
        ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, pcid_allc_lock: pcid_allocator_lock, ..container }
    } else { ContainerU { pcid_allc_lock: pcid_allocator_lock, ..container } };
    let containers = v.containers.insert(cpu.owning_ctn, released);
    let processes = v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] });
    let thread = v.threads[thrd_ptr];
    let process = processes[thread.owning_prc];
    let threads = process.owned_thrds.remove_value(thrd_ptr);
    let zombie = threads.len() == 0;
    DomainView {
        containers: Map::new(containers.dom(), |c: RwLockContainerPtr| {
            let ctn = containers[c];
            let quota_4k = if ctn.owned_pgs.contains(thrd_ptr) { (ctn.quota_4k + 1) as usize } else { ctn.quota_4k };
            if c == thread.owning_ctn {
                ContainerU {
                    zombie: ctn.zombie || (zombie && ctn.root_prc == thread.owning_prc), owned_thrds: ctn.owned_thrds.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie { ctn.free_pcids.insert(process.pcid) } else { ctn.free_pcids }, ..ctn
                }
            } else { ContainerU { quota_4k, ..ctn } }
        }),
        processes: processes.insert(thread.owning_prc, ProcessU {
            zombie, pt: if zombie { None } else { process.pt }, it: if zombie { None } else { process.it },
            quota_4k: (process.quota_4k + thread.quota_4k) as usize, quota_2m: (process.quota_2m + thread.quota_2m) as usize,
            quota_1g: (process.quota_1g + thread.quota_1g) as usize, owned_thrds: threads, ..process
        }),
        pci_attached: if zombie { v.pci_attached.insert(thread.owning_prc, Map::empty()) } else { v.pci_attached },
        threads: v.threads.remove(thrd_ptr),
        held_endpoints: v.held_endpoints.remove(thrd_ptr),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU {
            state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }
        })),
        ..v
    }
}

/// The view of `b` after an exit finish taken by a cpu of `b` is `thread_exit_finish_post_view` of its view before.
pub proof fn thread_exit_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_finish_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_finish_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_finish_post_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same exit finish, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the cpu, the
/// exiting thread, its process and container lie in `b`, and the view fixes which of its containers owns the thread's page.
pub proof fn thread_exit_finish_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        thread_exit_exit_step_pre(u1, cpu_id), thread_exit_exit_step(u1, n1, cpu_id),
        thread_exit_exit_step_pre(u2, cpu_id), thread_exit_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::ThreadExitFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::ThreadExitFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ThreadExitFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b); thread_exit_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `thread_exit_finish_step_lr` preserves isolation: the exiting thread holds no descriptor, waits on no
/// endpoint, and is no thread's rendezvous peer.
pub proof fn thread_exit_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id),
        thread_exit_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    assert(forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) ==> {
        &&& new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
        &&& new_u.prc_mp[p].pt is Some ==> new_u.prc_mp[p].pt == old_u.prc_mp[p].pt
        &&& new_u.prc_mp[p].it is Some ==> new_u.prc_mp[p].it == old_u.prc_mp[p].it
    });
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// The exit result of a cpu of `b` reads only the view of `b`: the cpu, its container with the running process and
/// thread, and the caller that thread serves, which shares its container.
pub proof fn thread_exit_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        u1.ctn_mp.dom().contains(b),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures thread_exit_syscall_result(u1, cpu_id) == thread_exit_syscall_result(u2, cpu_id),
{
    let cpu = u1.cpu_arr[cpu_id as int];
    let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
        &&& cpu.state is Running ==> v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& cpu.state is Running ==> v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        &&& cpu.state is Running && thread.caller is Some ==> v1.threads.dom().contains(thread.caller->Some_0) && v1.threads[thread.caller->Some_0] == v2.threads[thread.caller->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
}
} // verus!
