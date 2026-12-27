use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use crate::ni_kill_empty::view_dead_thread_freed;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use crate::ni_kill_process::memory_view_of_one_side_shrunk_implies_memory_iso_preserved;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn thread_exit_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let prc_ptr = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    match label {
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
    kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn)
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
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); reveal(kernel_u_object_page_owner_wf);
}

/// The view of `b` after a thread exit enter step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_enter_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let process = v.processes[prc_ptr];
    let thread = v.threads[thrd_ptr];
    let locked = DomainView {
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..thread }),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
        ..v
    };
    let woken = match thread.caller {
        Some(caller_ptr) => {
            let caller = locked.threads[caller_ptr];
            let released = locked.threads.insert(thrd_ptr, ThreadU { caller: None, ..locked.threads[thrd_ptr] });
            let scheduler = locked.containers[caller.owning_ctn].run_queues;
            if caller.state is DANGLING { view_dead_thread_freed(DomainView { threads: released, ..locked }, caller_ptr, None) }
            else {
                DomainView {
                    containers: locked.containers.insert(caller.owning_ctn, ContainerU {
                        run_queues: scheduler.update(cpu_id as int, scheduler[cpu_id as int].push(caller_ptr)), ..locked.containers[caller.owning_ctn]
                    }),
                    threads: released.insert(caller_ptr, ThreadU {
                        state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
                    }),
                    ..locked
                }
            }
        },
        None => locked,
    };
    DomainView { threads: woken.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExit { next: 0 }), ..woken.threads[thrd_ptr] }), ..woken }
}

/// The view of `b` after a thread exit enter step on a cpu of `b` is `thread_exit_enter_post_view` of its view before.
pub proof fn thread_exit_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_enter_step_pre(u, cpu_id), thread_exit_enter_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_enter_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_enter_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_enter_post_view); reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf);
        reveal(kernel_u_thread_caller_wf); reveal(kernel_u_object_page_owner_wf);
    };
}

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
    crate::ni_kill_process::kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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

/// A step that keeps the subtrees of `a` and `b` and the owner of every thread, and after which every endpoint is an endpoint
/// it had before with the same owner and queue and only holders it had before, preserves `endpoint_iso`.
pub proof fn endpoint_holders_kept_implies_endpoint_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), endpoint_iso(old_u, a, b),
        new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set, new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set,
        forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn,
        forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp.dom().contains(e) ==> {
            &&& old_u.edp_mp.dom().contains(e)
            &&& new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn && new_u.edp_mp[e].queue == old_u.edp_mp[e].queue
            &&& new_u.edp_mp[e].owning_thrds.subset_of(old_u.edp_mp[e].owning_thrds)
        },
    ensures endpoint_iso(new_u, a, b),
{
    reveal(kernel_u_endpoint_ownership_wf);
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
}

/// `endpoint_holders_kept_implies_endpoint_iso_preserved` for a step after which the queue of an endpoint may also have lost its
/// first entry.
pub proof fn endpoint_holders_kept_and_queues_dequeued_implies_endpoint_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), endpoint_iso(old_u, a, b),
        new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set, new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set,
        forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn,
        forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp.dom().contains(e) ==> {
            &&& old_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn
            &&& new_u.edp_mp[e].queue == old_u.edp_mp[e].queue || (old_u.edp_mp[e].queue.len() > 0 && new_u.edp_mp[e].queue == old_u.edp_mp[e].queue.skip(1))
            &&& new_u.edp_mp[e].owning_thrds.subset_of(old_u.edp_mp[e].owning_thrds)
        },
    ensures endpoint_iso(new_u, a, b),
{
    reveal(kernel_u_endpoint_ownership_wf);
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
        if new_u.edp_mp[e].queue == old_u.edp_mp[e].queue { assert(old_u.edp_mp[e].queue.contains(old_u.edp_mp[e].queue[j])); }
        else {
            assert(new_u.edp_mp[e].queue[j] == old_u.edp_mp[e].queue[j + 1]);
            assert(old_u.edp_mp[e].queue.contains(old_u.edp_mp[e].queue[j + 1]));
        }
    };
}

/// A step that meets the requirements of `endpoint_holders_kept_implies_endpoint_iso_preserved` for every endpoint but `ep`, which
/// it creates with an empty queue, an owner in `a`, and only holders that are threads of `a`, preserves `endpoint_iso`.
pub proof fn new_endpoint_of_domain_implies_endpoint_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr,
    ep: RwLockEndpointPtr)
    requires
        kernel_u_ownership_wf(old_u), endpoint_iso(old_u, a, b), domains_disjoint(old_u, a, b),
        new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set, new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set,
        forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn,
        forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp.dom().contains(e) && e != ep ==> {
            &&& old_u.edp_mp.dom().contains(e)
            &&& new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn && new_u.edp_mp[e].queue == old_u.edp_mp[e].queue
            &&& new_u.edp_mp[e].owning_thrds.subset_of(old_u.edp_mp[e].owning_thrds)
        },
        in_domain(old_u, a, new_u.edp_mp[ep].owning_ctn), new_u.edp_mp[ep].queue.len() == 0,
        forall|t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[ep].owning_thrds.contains((t, i))]
            new_u.edp_mp[ep].owning_thrds.contains((t, i)) ==> in_domain(old_u, a, new_u.thrd_mp[t].owning_ctn),
    ensures endpoint_iso(new_u, a, b),
{
    reveal(kernel_u_endpoint_ownership_wf);
    assert forall|c: RwLockContainerPtr| #![trigger in_domain(old_u, a, c)] in_domain(old_u, a, c) implies !in_domain(old_u, b, c) by {
        assert(!(old_u.ctn_mp[a].subtree_set.contains(c) && old_u.ctn_mp[b].subtree_set.contains(c)));
    };
    assert forall|e: RwLockEndpointPtr, t1: RwLockThreadPtr, i1: EndpointIdx, t2: RwLockThreadPtr, i2: EndpointIdx|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t1, i1)), new_u.edp_mp[e].owning_thrds.contains((t2, i2))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t1, i1)) && new_u.edp_mp[e].owning_thrds.contains((t2, i2))
        && in_domain(new_u, a, new_u.thrd_mp[t1].owning_ctn) implies !in_domain(new_u, b, new_u.thrd_mp[t2].owning_ctn) by {
        if e != ep { assert(old_u.edp_mp[e].owning_thrds.contains((t1, i1)) && old_u.edp_mp[e].owning_thrds.contains((t2, i2))); }
        else { assert(in_domain(old_u, a, new_u.thrd_mp[t2].owning_ctn)); }
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.edp_mp[e].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.edp_mp[e].owning_ctn)
        } by {
        if e != ep { assert(old_u.edp_mp[e].owning_thrds.contains((t, i))); }
        else { assert(in_domain(old_u, a, new_u.thrd_mp[t].owning_ctn) && in_domain(old_u, a, new_u.edp_mp[ep].owning_ctn)); }
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i)), new_u.edp_mp[e].queue[j]]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) && 0 <= j < new_u.edp_mp[e].queue.len() implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
        } by {
        assert(old_u.edp_mp[e].owning_thrds.contains((t, i)));
        assert(old_u.edp_mp[e].queue.contains(old_u.edp_mp[e].queue[j]));
    };
}

/// A step that meets the requirements of `endpoint_holders_kept_implies_endpoint_iso_preserved` for every endpoint but `ep`, which
/// keeps its owner and gains holders or queue entries only from threads of `a`, preserves `endpoint_iso` when the thread `h` of
/// `a` held `ep` at `hi` before the step.
pub proof fn endpoint_gains_threads_of_holder_domain_implies_endpoint_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr,
    b: RwLockContainerPtr, ep: RwLockEndpointPtr, h: RwLockThreadPtr, hi: EndpointIdx)
    requires
        kernel_u_ownership_wf(old_u), endpoint_iso(old_u, a, b), domains_disjoint(old_u, a, b),
        new_u.ctn_mp[a].subtree_set == old_u.ctn_mp[a].subtree_set, new_u.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set,
        old_u.edp_mp.dom().contains(ep), old_u.edp_mp[ep].owning_thrds.contains((h, hi)), in_domain(old_u, a, old_u.thrd_mp[h].owning_ctn),
        forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn,
        forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp.dom().contains(e) ==> {
            &&& old_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn
            &&& e != ep ==> new_u.edp_mp[e].queue == old_u.edp_mp[e].queue && new_u.edp_mp[e].owning_thrds.subset_of(old_u.edp_mp[e].owning_thrds)
        },
        forall|t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[ep].owning_thrds.contains((t, i))]
            new_u.edp_mp[ep].owning_thrds.contains((t, i)) ==> old_u.edp_mp[ep].owning_thrds.contains((t, i)) || in_domain(old_u, a, new_u.thrd_mp[t].owning_ctn),
        forall|j: int| #![trigger new_u.edp_mp[ep].queue[j]] 0 <= j < new_u.edp_mp[ep].queue.len() ==>
            (j < old_u.edp_mp[ep].queue.len() && new_u.edp_mp[ep].queue[j] == old_u.edp_mp[ep].queue[j])
            || in_domain(old_u, a, new_u.thrd_mp[new_u.edp_mp[ep].queue[j]].owning_ctn),
    ensures endpoint_iso(new_u, a, b),
{
    reveal(kernel_u_endpoint_ownership_wf);
    assert forall|c: RwLockContainerPtr| #![trigger in_domain(old_u, a, c)] in_domain(old_u, a, c) implies !in_domain(old_u, b, c) by {
        assert(!(old_u.ctn_mp[a].subtree_set.contains(c) && old_u.ctn_mp[b].subtree_set.contains(c)));
    };
    assert forall|e: RwLockEndpointPtr, t1: RwLockThreadPtr, i1: EndpointIdx, t2: RwLockThreadPtr, i2: EndpointIdx|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t1, i1)), new_u.edp_mp[e].owning_thrds.contains((t2, i2))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t1, i1)) && new_u.edp_mp[e].owning_thrds.contains((t2, i2))
        && in_domain(new_u, a, new_u.thrd_mp[t1].owning_ctn) implies !in_domain(new_u, b, new_u.thrd_mp[t2].owning_ctn) by {
        if e != ep { assert(old_u.edp_mp[e].owning_thrds.contains((t1, i1)) && old_u.edp_mp[e].owning_thrds.contains((t2, i2))); }
        else if old_u.edp_mp[ep].owning_thrds.contains((t2, i2)) { assert(old_u.thrd_mp.dom().contains(t2)); }
        else { assert(in_domain(old_u, a, new_u.thrd_mp[t2].owning_ctn)); }
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.edp_mp[e].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.edp_mp[e].owning_ctn)
        } by {
        if e != ep || old_u.edp_mp[ep].owning_thrds.contains((t, i)) { assert(old_u.edp_mp[e].owning_thrds.contains((t, i))); }
        else { assert(in_domain(old_u, a, new_u.thrd_mp[t].owning_ctn)); }
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i)), new_u.edp_mp[e].queue[j]]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) && 0 <= j < new_u.edp_mp[e].queue.len() implies {
            &&& in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
            &&& in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)
        } by {
        if e != ep {
            assert(old_u.edp_mp[e].owning_thrds.contains((t, i)));
            assert(old_u.edp_mp[e].queue.contains(old_u.edp_mp[e].queue[j]));
        } else {
            if old_u.edp_mp[ep].owning_thrds.contains((t, i)) { assert(old_u.thrd_mp.dom().contains(t)); }
            else { assert(in_domain(old_u, a, new_u.thrd_mp[t].owning_ctn)); }
            if j < old_u.edp_mp[ep].queue.len() && new_u.edp_mp[ep].queue[j] == old_u.edp_mp[ep].queue[j] {
                assert(old_u.edp_mp[ep].queue.contains(old_u.edp_mp[ep].queue[j]));
            } else { assert(in_domain(old_u, a, new_u.thrd_mp[new_u.edp_mp[ep].queue[j]].owning_ctn)); }
        }
    };
}

/// The step of `thread_exit_enter_step_lr` preserves isolation.
pub proof fn thread_exit_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        thread_exit_enter_step_pre(old_u, cpu_id),
        thread_exit_enter_step(old_u, new_u, cpu_id),
        kernel_u_ownership_wf(new_u),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_enter_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reveal(thread_exit_enter_step);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    assert(old_u.thrd_mp[thrd_ptr].caller is Some ==> !(old_u.thrd_mp[old_u.thrd_mp[thrd_ptr].caller->Some_0].state is IPC_TRANSIT));
    if old_u.thrd_mp[thrd_ptr].caller is Some && old_u.thrd_mp[old_u.thrd_mp[thrd_ptr].caller->Some_0].state is DANGLING {
        reveal(kernel_u_endpoint_ownership_wf);
        let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
        assert(removed.contains(old_u.thrd_mp[thrd_ptr].caller->Some_0));
        assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
    } else {
        assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
        thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
    }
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
            threads: v.threads.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, fp: None, ..v.threads[thrd_ptr] }),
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

/// The view of `b` after a `thread_exit_drop` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_drop_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let index = thread_exit_first_held_descriptor(thread.edp_descriptors, thread.syscall_progress->Some_0->ThreadExit_next as int);
    thread_exit_descriptor_dropped_view(v, thrd_ptr, index, ThreadU {
        edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
    })
}

/// The view of `b` after a `thread_exit_drop` step on a cpu of `b` is `thread_exit_drop_post_view` of its view before.
pub proof fn thread_exit_drop_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), kernel_u_ownership_wf(n),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_drop_step_pre(u, cpu_id), thread_exit_drop_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_drop_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_drop_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_drop_post_view); let thrd_ptr = u.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_descriptor_dropped_implies_domain_view_is_dropped_view(u, n, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
    };
}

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
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])); assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_drop_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_drop_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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

/// The view of `b` after a `thread_exit_release` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_release_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let index = thread_exit_first_held_descriptor(thread.edp_descriptors, thread.syscall_progress->Some_0->ThreadExit_next as int);
    thread_exit_endpoint_released_view(v, thrd_ptr, index, ThreadU {
        edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
    })
}

/// The view of `b` after a `thread_exit_release` step on a cpu of `b` is `thread_exit_release_post_view` of its view before.
pub proof fn thread_exit_release_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), kernel_u_ownership_wf(n),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_drop_step_pre(u, cpu_id), thread_exit_release_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_release_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_release_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_release_post_view); let thrd_ptr = u.cpu_arr[cpu_id as int].current_thrd->Some_0;
        let thread = u.thrd_mp[thrd_ptr];
        let next = thread.syscall_progress->Some_0->ThreadExit_next as int;
        let index = thread_exit_first_held_descriptor(thread.edp_descriptors, next);
        reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); reveal(kernel_u_cpu_ownership_wf);
        thread_exit_first_held_descriptor_implies_earlier_descriptors_empty(thread.edp_descriptors, next);
        if index >= thread.edp_descriptors.len() {
            assert(thread.edp_descriptors.update(index, None) =~= thread.edp_descriptors); reveal(kernel_u_endpoint_ownership_wf);
            assert(n.thrd_mp[thrd_ptr].edp_descriptors[(index as EndpointIdx) as int] is Some);
        }
        thread_exit_endpoint_released_implies_domain_view_is_released_view(u, n, b, thrd_ptr, index, ThreadU {
            edp_descriptors: thread.edp_descriptors.update(index, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (index + 1) as EndpointIdx }), ..thread
        });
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
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])); assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_release_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_release_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released);
    assert(old_u.thrd_mp.dom().contains(old_u.cpu_arr[cpu_id as int].current_thrd->Some_0)) by { reveal(thread_exit_drop_step_pre); };
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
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
    reveal(kernel_u_process_pci_functions_released);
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
    reveal(kernel_u_process_pci_functions_released);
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
    reveal(kernel_u_process_pci_functions_released);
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

/// The view of `b` after a `thread_exit_tlb_flush` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_tlb_flush_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let ctn_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
    let container = v.containers[ctn_ptr];
    DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }), ..v }
}

/// The view of `b` after a `thread_exit_tlb_flush` step on a cpu of `b` is `thread_exit_tlb_flush_post_view` of its view before.
pub proof fn thread_exit_tlb_flush_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_flush_step_pre(u, cpu_id), current_process_tlb_flush_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_tlb_flush_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_tlb_flush_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_tlb_flush_post_view); reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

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
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_tlb_flush_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_tlb_flush_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
{ reveal(kernel_u_process_iommu_leaf_removed); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); reveal(kernel_u_cpu_ownership_wf); }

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
    reveal(kernel_u_process_iommu_leaf_removed);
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
    reveal(kernel_u_process_iommu_leaf_removed);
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

/// The view of `b` after a `thread_exit_quota` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_quota_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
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
}

/// The view of `b` after a `thread_exit_quota` step on a cpu of `b` is `thread_exit_quota_post_view` of its view before.
pub proof fn thread_exit_quota_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_return_quota_step_pre(u, cpu_id), thread_exit_return_quota_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_quota_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_quota_post_view(domain_view(u, b), cpu_id)) by { reveal(thread_exit_quota_post_view); reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step); reveal(kernel_u_cpu_ownership_wf); };
}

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
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_quota_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_quota_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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

/// The view of `b` after a `thread_exit_unlock_table` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn thread_exit_unlock_table_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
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
}

/// The view of `b` after a `thread_exit_unlock_table` step on a cpu of `b` is `thread_exit_unlock_table_post_view` of its view before.
pub proof fn thread_exit_unlock_table_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_unlock_table_step_pre(u, cpu_id), thread_exit_unlock_table_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_unlock_table_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_unlock_table_post_view(domain_view(u, b), cpu_id)) by { reveal(thread_exit_unlock_table_post_view); reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step); reveal(kernel_u_cpu_ownership_wf); };
}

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
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    thread_exit_unlock_table_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_unlock_table_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
{
    if old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { thread_exit_finish_root_step_implies_other_view_unchanged(old_u, new_u, cpu_id, a, b); }
    else { thread_exit_finish_nonroot_step_implies_other_view_unchanged(old_u, new_u, cpu_id, a, b); }
}

/// `thread_exit_finish_step_lr` for a thread of its container's root process, whose exit also releases the cpu and the container.
proof fn thread_exit_finish_root_step_implies_other_view_unchanged(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id), thread_exit_exit_step(old_u, new_u, cpu_id),
        old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0,
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    reveal(container_release_step_pre);
    let cpu = old_u.cpu_arr[cpu_id as int];
    let e = cpu_and_container_unlocked(new_u, cpu_id);
    thread_exit_finish_root_step_implies_other_view_threads_and_processes_unchanged(old_u, new_u, cpu_id, a, b);
    thread_exit_finish_root_step_implies_other_view_containers_and_cpus_unchanged(old_u, new_u, cpu_id, a, b);
    assert(domain_view(e, b) =~~= domain_view(old_u, b));
    assert(e.cpu_arr[cpu_id as int].owning_ctn == cpu.owning_ctn);
    assert(new_u.cpu_arr[cpu_id as int].owning_ctn == cpu.owning_ctn);
    assert(in_domain(old_u, a, cpu.owning_ctn));
    assert(!in_domain(old_u, b, cpu.owning_ctn));
    assert(e.ctn_mp[b].subtree_set == old_u.ctn_mp[b].subtree_set || b == cpu.owning_ctn);
    assert(!in_domain(new_u, b, cpu.owning_ctn));
    cpu_and_container_unlocked_keeps_other_view(new_u, cpu_id, b);
}

/// The threads, endpoints, held endpoints, processes, and attached PCI functions of the view of `b` after a root-process exit finish on a cpu of `a`, with the cpu and container
/// released, are those before the step (one part of `thread_exit_finish_root_step_implies_other_view_unchanged`).
proof fn thread_exit_finish_root_step_implies_other_view_threads_and_processes_unchanged(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id), thread_exit_exit_step(old_u, new_u, cpu_id),
        old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0,
    ensures ({
        let w = domain_view(cpu_and_container_unlocked(new_u, cpu_id), b);
        let v = domain_view(old_u, b);
        w.threads =~= v.threads && w.endpoints =~= v.endpoints && w.held_endpoints =~~= v.held_endpoints
            && w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
    }),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    reveal(container_release_step_pre);
    assert(({
        let w = domain_view(cpu_and_container_unlocked(new_u, cpu_id), b);
        let v = domain_view(old_u, b);
        w.threads =~= v.threads && w.endpoints =~= v.endpoints && w.held_endpoints =~~= v.held_endpoints
            && w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
    }));
}

/// The containers, cpus, kernel L4 end, and BAR table of the view of `b` after a root-process exit finish on a cpu of `a`, with the cpu and container
/// released, are those before the step (one part of `thread_exit_finish_root_step_implies_other_view_unchanged`).
proof fn thread_exit_finish_root_step_implies_other_view_containers_and_cpus_unchanged(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id), thread_exit_exit_step(old_u, new_u, cpu_id),
        old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0,
        ({
            let w = domain_view(cpu_and_container_unlocked(new_u, cpu_id), b);
            let v = domain_view(old_u, b);
            w.threads =~= v.threads && w.endpoints =~= v.endpoints && w.held_endpoints =~~= v.held_endpoints
                && w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
    ensures ({
        let w = domain_view(cpu_and_container_unlocked(new_u, cpu_id), b);
        let v = domain_view(old_u, b);
        w.containers =~= v.containers && w.cpus =~= v.cpus && w.kernel_l4_end == v.kernel_l4_end
            && w.pci_bars == v.pci_bars
    }),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    reveal(container_release_step_pre);
    assert(({
        let w = domain_view(cpu_and_container_unlocked(new_u, cpu_id), b);
        let v = domain_view(old_u, b);
        w.containers =~= v.containers && w.cpus =~= v.cpus && w.kernel_l4_end == v.kernel_l4_end
            && w.pci_bars == v.pci_bars
    }));
}

/// `thread_exit_finish_step_lr` for a thread of a non-root process.
proof fn thread_exit_finish_nonroot_step_implies_other_view_unchanged(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        thread_exit_exit_step_pre(old_u, cpu_id), thread_exit_exit_step(old_u, new_u, cpu_id),
        old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].depth != 0,
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf); }

/// A state whose cpu `cpu_id` and container of that cpu `cpu_and_container_unlocked` releases keeps the view of a domain that holds
/// neither.
proof fn cpu_and_container_unlocked_keeps_other_view(n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id), n.cpu_arr.len() == NUM_CPUS,
        n.ctn_mp.dom().contains(n.cpu_arr[cpu_id as int].owning_ctn),
        !in_domain(n, b, n.cpu_arr[cpu_id as int].owning_ctn),
    ensures domain_view(cpu_and_container_unlocked(n, cpu_id), b) =~~= domain_view(n, b),
{
    let e = cpu_and_container_unlocked(n, cpu_id);
    let c = n.cpu_arr[cpu_id as int].owning_ctn;
    assert(c != b);
    assert(e.ctn_mp[b] == n.ctn_mp[b]);
    assert(e.ctn_mp.dom() =~= n.ctn_mp.dom());
    assert(forall|x: RwLockContainerPtr| #![trigger in_domain(e, b, x)] in_domain(e, b, x) == in_domain(n, b, x));
    assert(domain_view(e, b).cpus =~= domain_view(n, b).cpus);
    assert(domain_view(e, b).containers =~= domain_view(n, b).containers);
}

/// A state whose cpu `cpu_id` and container of that cpu lie in the domain of `b` has the view of `b` of its state with both released
/// by `cpu_and_container_unlocked`, with the cpu and the container put back.
proof fn cpu_and_container_unlocked_relocked_view(n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id), n.cpu_arr.len() == NUM_CPUS,
        n.ctn_mp.dom().contains(n.cpu_arr[cpu_id as int].owning_ctn),
        in_domain(n, b, n.cpu_arr[cpu_id as int].owning_ctn),
    ensures ({
        let e = cpu_and_container_unlocked(n, cpu_id);
        let c = n.cpu_arr[cpu_id as int].owning_ctn;
        let ev = domain_view(e, b);
        domain_view(n, b) =~~= DomainView { cpus: ev.cpus.update(cpu_id as int, Some(n.cpu_arr[cpu_id as int])), containers: ev.containers.insert(c, n.ctn_mp[c]), ..ev }
    }),
{
    let e = cpu_and_container_unlocked(n, cpu_id);
    let c = n.cpu_arr[cpu_id as int].owning_ctn;
    assert(e.ctn_mp[b].subtree_set == n.ctn_mp[b].subtree_set);
    assert(e.ctn_mp.dom() =~= n.ctn_mp.dom());
    assert(forall|x: RwLockContainerPtr| #![trigger in_domain(e, b, x)] in_domain(e, b, x) == in_domain(n, b, x));
    let ev = domain_view(e, b);
    assert(domain_view(n, b).cpus =~= ev.cpus.update(cpu_id as int, Some(n.cpu_arr[cpu_id as int])));
    assert(domain_view(n, b).containers =~= ev.containers.insert(c, n.ctn_mp[c]));
}

/// The view of `b` after an exit finish taken by a cpu of `b`, from its view `v` before the step, with the cpu and, for a root
/// process, its container released.
#[verifier::opaque]
pub open spec fn thread_exit_finish_exited_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let container = v.containers[cpu.owning_ctn];
    let released = if v.processes[prc_ptr].depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let containers = v.containers.insert(cpu.owning_ctn, released);
    let processes = v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] });
    let thread = v.threads[thrd_ptr];
    let process = processes[thread.owning_prc];
    let threads = process.owned_thrds.remove_value(thrd_ptr);
    let zombie = threads.len() == 0;
    let sole_holder = view_sole_live_pcid_holder(v, thread.owning_prc);
    DomainView {
        containers: Map::new(containers.dom(), |c: RwLockContainerPtr| {
            let ctn = containers[c];
            let quota_4k = if ctn.owned_pgs.contains(thrd_ptr) { (ctn.quota_4k + 1) as usize } else { ctn.quota_4k };
            if c == thread.owning_ctn {
                ContainerU {
                    zombie: ctn.zombie || (zombie && ctn.root_prc == thread.owning_prc), owned_thrds: ctn.owned_thrds.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie && sole_holder { ctn.free_pcids.push(process.pcid) } else { ctn.free_pcids }, ..ctn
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

/// The view of `b` after an exit finish taken by a cpu of `b`, from its view `v` before the step: for a root process the cpu and its
/// container stay write-held by the cpu for the release step, the cpu in its kernel step and the container under its recorded owner.
pub open spec fn thread_exit_finish_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let exited = thread_exit_finish_exited_view(v, cpu_id);
    let held = LockStateU::WriteLocked { writer: cpu_id };
    if v.processes[cpu.current_prc->Some_0].depth == 0 {
        DomainView {
            cpus: exited.cpus.update(cpu_id as int, Some(CpuU { lock_state: held, op: CpuOpState::InStep, ..exited.cpus[cpu_id as int]->Some_0 })),
            containers: exited.containers.insert(cpu.owning_ctn, ContainerU {
                lock_state: held, write_owner: v.containers[cpu.owning_ctn].write_owner, ..exited.containers[cpu.owning_ctn]
            }),
            ..exited
        }
    } else { exited }
}

/// The view of `b` after an exit finish taken by a cpu of `b`, with the cpu and, for a root process, its container released, is
/// `thread_exit_finish_exited_view` of its view before.
proof fn thread_exit_finish_step_implies_domain_view_is_exited_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
    ensures
        domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b)
            == thread_exit_finish_exited_view(domain_view(u, b), cpu_id),
{
    thread_exit_finish_step_implies_exited_view_threads_and_cpus(u, n, cpu_id, b);
    thread_exit_finish_step_implies_exited_view_processes(u, n, cpu_id, b);
    thread_exit_finish_step_implies_exited_view_containers(u, n, cpu_id, b);
    assert(domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b)
        =~~= thread_exit_finish_exited_view(domain_view(u, b), cpu_id));
}

/// The threads, held endpoints, and cpus of the view of `b` after an exit finish taken by a cpu of `b` are those of
/// `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_domain_view_is_exited_view`).
proof fn thread_exit_finish_step_implies_exited_view_threads_and_cpus(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
    ensures ({
        let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
            && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
    }),
{
    let n = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    let cpu = u.cpu_arr[cpu_id as int];
    let (ctn_ptr, prc_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0);
    let container = u.ctn_mp[ctn_ptr];
    let process = u.prc_mp[prc_ptr];
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..u
    };
    assert(u.prc_mp.dom().contains(prc_ptr) && in_domain(u, b, process.owning_ctn) && u.thrd_mp[cpu.current_thrd->Some_0].owning_prc == prc_ptr) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(unlocked.prc_mp.dom() =~= u.prc_mp.dom());
    process_sole_live_pcid_holder_from_view(u, unlocked, prc_ptr, b);
    assert({
        let w = domain_view(n, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
            && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
    }) by {
        reveal(thread_exit_finish_exited_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The processes and attached PCI functions of the view of `b` after an exit finish taken by a cpu of `b` are those of
/// `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_domain_view_is_exited_view`).
proof fn thread_exit_finish_step_implies_exited_view_processes(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
        ({
            let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
                && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
        }),
    ensures ({
        let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
    }),
{
    let n = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    let cpu = u.cpu_arr[cpu_id as int];
    let (ctn_ptr, prc_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0);
    let container = u.ctn_mp[ctn_ptr];
    let process = u.prc_mp[prc_ptr];
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..u
    };
    assert(u.prc_mp.dom().contains(prc_ptr) && in_domain(u, b, process.owning_ctn) && u.thrd_mp[cpu.current_thrd->Some_0].owning_prc == prc_ptr) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(unlocked.prc_mp.dom() =~= u.prc_mp.dom());
    process_sole_live_pcid_holder_from_view(u, unlocked, prc_ptr, b);
    assert({
        let w = domain_view(n, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
    }) by {
        reveal(thread_exit_finish_exited_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The containers of the view of `b` after an exit finish taken by a cpu of `b` are those of
/// `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_domain_view_is_exited_view`).
proof fn thread_exit_finish_step_implies_exited_view_containers(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
        ({
            let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
                && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
        }),
        ({
            let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
    ensures ({
        let w = domain_view(if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n }, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.containers =~= v.containers
    }),
{
    let e = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    thread_exit_finish_step_implies_exited_view_containers_domain(u, n, e, cpu_id, b);
    thread_exit_finish_step_implies_exited_view_containers_own(u, n, e, cpu_id, b);
    thread_exit_finish_step_implies_exited_view_containers_other(u, n, e, cpu_id, b);
    let w = domain_view(e, b);
    let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
    assert forall|c: RwLockContainerPtr| #![trigger w.containers[c]] w.containers.dom().contains(c) implies w.containers[c] == v.containers[c] by {
        if c == u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn {}
    };
    assert(w.containers =~= v.containers);
}

/// The containers of the view after the exit finish are those of `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_exited_view_containers`).
proof fn thread_exit_finish_step_implies_exited_view_containers_domain(u: KernelU, n: KernelU, e: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
        e == if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n },
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
                && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
        }),
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
    ensures ({
        let w = domain_view(e, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.containers.dom() =~= v.containers.dom()
    }),
{
    let n = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    let cpu = u.cpu_arr[cpu_id as int];
    let (ctn_ptr, prc_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0);
    let container = u.ctn_mp[ctn_ptr];
    let process = u.prc_mp[prc_ptr];
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..u
    };
    assert(u.prc_mp.dom().contains(prc_ptr) && in_domain(u, b, process.owning_ctn) && u.thrd_mp[cpu.current_thrd->Some_0].owning_prc == prc_ptr) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(unlocked.prc_mp.dom() =~= u.prc_mp.dom());
    process_sole_live_pcid_holder_from_view(u, unlocked, prc_ptr, b);
    assert(({
        let w = domain_view(n, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.containers.dom() =~= v.containers.dom()
    })) by {
        reveal(thread_exit_finish_exited_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The exiting thread's container in the view after the exit finish is the one of `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_exited_view_containers`).
proof fn thread_exit_finish_step_implies_exited_view_containers_own(u: KernelU, n: KernelU, e: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
        e == if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n },
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
                && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
        }),
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.containers.dom() =~= v.containers.dom()
        }),
    ensures ({
        let w = domain_view(e, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.containers.dom().contains(u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn) ==> w.containers[u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn] == v.containers[u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn]
    }),
{
    let n = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    let cpu = u.cpu_arr[cpu_id as int];
    let (ctn_ptr, prc_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0);
    let container = u.ctn_mp[ctn_ptr];
    let process = u.prc_mp[prc_ptr];
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..u
    };
    assert(u.prc_mp.dom().contains(prc_ptr) && in_domain(u, b, process.owning_ctn) && u.thrd_mp[cpu.current_thrd->Some_0].owning_prc == prc_ptr) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(unlocked.prc_mp.dom() =~= u.prc_mp.dom());
    process_sole_live_pcid_holder_from_view(u, unlocked, prc_ptr, b);
    assert(({
        let w = domain_view(n, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        w.containers.dom().contains(u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn) ==> w.containers[u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn] == v.containers[u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn]
    })) by {
        reveal(thread_exit_finish_exited_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Every other container in the view after the exit finish is the one of `thread_exit_finish_exited_view` (one part of `thread_exit_finish_step_implies_exited_view_containers`).
proof fn thread_exit_finish_step_implies_exited_view_containers_other(u: KernelU, n: KernelU, e: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
        e == if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n },
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.threads =~= v.threads && w.held_endpoints =~= v.held_endpoints && w.cpus =~= v.cpus
                && w.endpoints =~= v.endpoints && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
        }),
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
        ({
            let w = domain_view(e, b);
            let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
            w.containers.dom() =~= v.containers.dom()
        }),
    ensures
        forall|c: RwLockContainerPtr| #![trigger domain_view(e, b).containers[c]] domain_view(e, b).containers.dom().contains(c) && c != u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn
            ==> domain_view(e, b).containers[c] == thread_exit_finish_exited_view(domain_view(u, b), cpu_id).containers[c],
{
    let n = if u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].depth == 0 { cpu_and_container_unlocked(n, cpu_id) } else { n };
    let cpu = u.cpu_arr[cpu_id as int];
    let (ctn_ptr, prc_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0);
    let container = u.ctn_mp[ctn_ptr];
    let process = u.prc_mp[prc_ptr];
    let released = if process.depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..process }),
        ..u
    };
    assert(u.prc_mp.dom().contains(prc_ptr) && in_domain(u, b, process.owning_ctn) && u.thrd_mp[cpu.current_thrd->Some_0].owning_prc == prc_ptr) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(unlocked.prc_mp.dom() =~= u.prc_mp.dom());
    process_sole_live_pcid_holder_from_view(u, unlocked, prc_ptr, b);
    assert(({
        let w = domain_view(n, b);
        let v = thread_exit_finish_exited_view(domain_view(u, b), cpu_id);
        forall|c: RwLockContainerPtr| #![trigger w.containers[c]] w.containers.dom().contains(c) && c != u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn ==> w.containers[c] == v.containers[c]
    })) by {
        reveal(thread_exit_finish_exited_view); reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
        reveal(kernel_u_cpu_ownership_wf);
    };
}


/// The view of `b` after an exit finish taken by a cpu of `b` is `thread_exit_finish_post_view` of its view before.
pub proof fn thread_exit_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        thread_exit_exit_step_pre(u, cpu_id), thread_exit_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_finish_post_view(domain_view(u, b), cpu_id),
{
    thread_exit_finish_step_implies_domain_view_is_exited_view(u, n, cpu_id, b);
    let cpu = u.cpu_arr[cpu_id as int];
    assert(domain_view(u, b).cpus[cpu_id as int] == Some(cpu) && domain_view(u, b).processes.dom().contains(cpu.current_prc->Some_0)
        && domain_view(u, b).processes[cpu.current_prc->Some_0] == u.prc_mp[cpu.current_prc->Some_0]) by {
        reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    if u.prc_mp[cpu.current_prc->Some_0].depth == 0 {
        let e = cpu_and_container_unlocked(n, cpu_id);
        assert(container_release_step_pre(n, cpu_id)) by { reveal(thread_exit_exit_step); };
        assert(n.cpu_arr.len() == NUM_CPUS && n.ctn_mp.dom().contains(n.cpu_arr[cpu_id as int].owning_ctn)
            && n.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            && n.ctn_mp[n.cpu_arr[cpu_id as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: cpu_id })) by { reveal(container_release_step_pre); };
        assert(e.cpu_arr[cpu_id as int].owning_ctn == cpu.owning_ctn) by {
            reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf);
        };
        let c = cpu.owning_ctn;
        assert(in_domain(n, b, c) && e.ctn_mp[b].subtree_set == n.ctn_mp[b].subtree_set) by {
            assert(in_domain(u, b, c));
            reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
        };
        cpu_and_container_unlocked_relocked_view(n, cpu_id, b);
        let ev = domain_view(e, b);
        assert(n.cpu_arr[cpu_id as int].op is InStep && n.ctn_mp[c].write_owner == u.ctn_mp[c].write_owner) by { reveal(thread_exit_exit_step); };
        assert(u.ctn_mp.dom().contains(c) && in_domain(u, b, c)) by { reveal(thread_exit_exit_step_pre); reveal(kernel_u_cpu_ownership_wf); };
        assert(u.ctn_mp.dom().filter(|x: RwLockContainerPtr| in_domain(u, b, x)).contains(c));
        assert(domain_view(u, b).containers.dom().contains(c) && domain_view(u, b).containers[c] == u.ctn_mp[c]);
        assert(ev.cpus[cpu_id as int] == Some(e.cpu_arr[cpu_id as int]) && ev.containers.dom().contains(c) && ev.containers[c] == e.ctn_mp[c]);
        assert((CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..e.cpu_arr[cpu_id as int] }) == n.cpu_arr[cpu_id as int]);
        assert((ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: u.ctn_mp[c].write_owner, ..e.ctn_mp[c] }) == n.ctn_mp[c]);
        assert(domain_view(n, b) =~~= thread_exit_finish_post_view(domain_view(u, b), cpu_id));
    }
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
    reveal(container_release_step_pre);
    let cpu = old_u.cpu_arr[cpu_id as int];
    if old_u.prc_mp[cpu.current_prc->Some_0].depth == 0 {
        let e = cpu_and_container_unlocked(new_u, cpu_id);
        assert(e.cpu_arr[cpu_id as int].owning_ctn == cpu.owning_ctn);
        assert(new_u.ctn_mp.dom() =~= e.ctn_mp.dom());
        assert(forall|x: RwLockContainerPtr| #![trigger new_u.ctn_mp[x]] new_u.ctn_mp[x].subtree_set == e.ctn_mp[x].subtree_set);
    }
    assert(forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) ==> {
        &&& new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
        &&& new_u.prc_mp[p].pt is Some ==> new_u.prc_mp[p].pt == old_u.prc_mp[p].pt
        &&& new_u.prc_mp[p].it is Some ==> new_u.prc_mp[p].it == old_u.prc_mp[p].it
    });
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_of_one_side_shrunk_implies_memory_iso_preserved(old_u, new_u, a, b);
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
