use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_container_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thread = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0];
    let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_ctn->Some_0;
    match label {
        StepLabel::NewContainerFinish => StepChoice::Thread(new_u.prc_mp[old_u.ctn_mp[child].root_prc].owned_thrds.last()),
        StepLabel::NewContainerPublish => {
            let created = new_u.ctn_mp[thread.owning_ctn].children.last();
            StepChoice::ContainerCreated(created, new_u.ctn_mp[created].root_prc, new_u.ctn_mp[created].cpu_set,
                old_u.ctn_mp[thread.owning_ctn].owned_pgs.difference(new_u.ctn_mp[thread.owning_ctn].owned_pgs))
        },
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn new_container_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering container creation on a cpu of `a`, which holds itself and its container since the container lock step, locks only
/// objects of `a`.
pub proof fn new_container_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_enter_step_pre(old_u, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(old_u, new_u, cpu_id, range, funding, process_quota, transfer_cpu, regs, uses_fp, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same container creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The endpoint it locks is one the running thread holds, so the view of `b` holds it.
pub proof fn new_container_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_enter_step_pre(u1, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(u1, n1, cpu_id, range, funding, process_quota, transfer_cpu, regs, uses_fp, ep_idx),
        new_container_enter_step_pre(u2, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(u2, n2, cpu_id, range, funding, process_quota, transfer_cpu, regs, uses_fp, ep_idx),
        step_choice(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index: ep_idx }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let progress = SyscallProgress::NewContainer(NewContainerProgress { range, funding, prc_quota: process_quota, transfer_cpu_id: transfer_cpu, regs, uses_fp, edp_idx: ep_idx, child_ctn: None });
        let ep_ptr = thread.edp_descriptors[ep_idx->Some_0 as int]->Some_0;
        let endpoint = EndpointU { lock_state: locked, ..v.held_endpoints[thrd_ptr][ep_idx->Some_0 as int]->Some_0 };
        DomainView {
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: locked, ..v.containers[thread.owning_ctn] }),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                lock_state: locked, pt: Some(PageTableU {
                    lock_state: table.lock_state.with_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_locking_range(table.pt_window_locks, range, cpu_id), ..table
                }), ..process
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(progress), ..thread }),
            endpoints: if ep_idx is Some && v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, endpoint) } else { v.endpoints },
            held_endpoints: if ep_idx is Some {
                Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                    |i: int| if v.threads[t].edp_descriptors[i] == Some(ep_ptr) { Some(endpoint) } else { v.held_endpoints[t][i] }))
            } else { v.held_endpoints }, ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_container_enter_step_lr` preserves isolation.
pub proof fn new_container_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_enter_step_pre(old_u, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(old_u, new_u, cpu_id, range, funding, process_quota, transfer_cpu, regs, uses_fp, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn);
    assert(new_u.edp_mp.dom() =~= old_u.edp_mp.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp[e].owning_thrds == old_u.edp_mp[e].owning_thrds
        && new_u.edp_mp[e].queue == old_u.edp_mp[e].queue && new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Publishing a container on a cpu of `a` adds a child of a container of `a`, with a root process with
/// empty tables, to every subtree that contains its parent, none of which is `b` or below it, and moves an
/// Off cpu of the parent into the child.
pub proof fn new_container_publish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_publish_step_pre(old_u, cpu_id),
        new_container_publish_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
}

/// The view of `b` after a container publication on a cpu of `b`, from its view `v` before and the step's `choice`: the new child
/// container, its root process and cpu set, and the pages it takes from the running thread's container.
#[verifier::opaque]
pub open spec fn new_container_publish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let record = thread.syscall_progress->Some_0->NewContainer_0;
    let parent = thread.owning_ctn;
    let (child, process, cpu_set, moved) = (choice->ContainerCreated_0, choice->ContainerCreated_1, choice->ContainerCreated_2, choice->ContainerCreated_3);
    let ancestors = v.containers[parent].uppertree_seq.push(parent);
    let origin = Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child), ..record });
    let sharing = SyscallProgress::Share4k { source_range: record.range, target_range: record.range, shared: 0, directory: Map4kDirectory::None, origin };
    let transfer = record.transfer_cpu_id;
    DomainView {
        containers: Map::new(v.containers.dom().insert(child), |c: RwLockContainerPtr| if c == child {
            ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors,
                subtree_set: Set::empty(), root_prc: process, owned_prcs: set![process], owned_thrds: Set::empty(), owned_edps: Set::empty(), owned_pgs: moved,
                parent: Some(parent), depth: (v.containers[parent].depth + 1) as usize, run_queues: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
                cpu_set, cpu_set_lock: LockStateU::Unlocked, cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false),
                free_pcids: pcid_initial_free_stack(),
                quota_4k: (record.funding - record.prc_quota) as usize, quota_2m: 0, quota_1g: 0, being_killed: false, cpu_set_killed: false,
            }
        } else {
            ContainerU {
                children: if c == parent { v.containers[c].children.push(child) } else { v.containers[c].children },
                subtree_set: if ancestors.contains(c) { v.containers[c].subtree_set.insert(child) } else { v.containers[c].subtree_set },
                owned_pgs: if c == parent { v.containers[c].owned_pgs.difference(moved) } else { v.containers[c].owned_pgs },
                cpu_set_lock: if c == parent { LockStateU::Unlocked } else { v.containers[c].cpu_set_lock },
                ..v.containers[c]
            }
        }),
        processes: v.processes.insert(process, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
            pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() }),
            it: None, pcid: 1usize, owning_ctn: child, quota_4k: record.prc_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
        }),
        pci_attached: v.pci_attached.insert(process, Map::empty()),
        threads: v.threads.insert(thrd_ptr, ThreadU {
            quota_4k: (thread.quota_4k - 8 - record.funding) as usize, quota_2m: (thread.quota_2m - 2) as usize, syscall_progress: Some(sharing), ..thread
        }),
        cpus: v.cpus.update(transfer as int, Some(CpuU { lock_state: LockStateU::Unlocked, owning_ctn: child, ..v.cpus[transfer as int]->Some_0 })),
        ..v
    }
}

/// The view of `b` after a container publication on a cpu of `b` is `new_container_publish_post_view` of its view before.
pub proof fn new_container_publish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_container_publish_step_pre(u, cpu_id), new_container_publish_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_container_publish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewContainerPublish, u, n, cpu_id, b)),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created); reveal(kernel_u_cpu_ownership_wf);
    let thrd_ptr = u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let parent = u.thrd_mp[thrd_ptr].owning_ctn;
    let choice = step_choice(StepLabel::NewContainerPublish, u, n, cpu_id, b);
    let child = choice->ContainerCreated_0;
    let ancestors = u.ctn_mp[parent].uppertree_seq.push(parent);
    assert(ancestors.contains(b)) by {
        reveal(kernel_u_container_tree_wf);
        if parent != b { assert(u.ctn_mp[parent].uppertree_seq.contains(b)); }
    };
    assert(n.ctn_mp[parent].owned_pgs =~= u.ctn_mp[parent].owned_pgs.difference(choice->ContainerCreated_3));
    assert(n.ctn_mp[b].subtree_set =~= u.ctn_mp[b].subtree_set.insert(child));
    let (nv, pv) = (domain_view(n, b), new_container_publish_post_view(domain_view(u, b), cpu_id, choice));
    assert(nv.cpus =~= pv.cpus) by { reveal(new_container_publish_post_view); };
    assert(nv.containers =~= pv.containers) by { reveal(new_container_publish_post_view); reveal(kernel_u_container_tree_wf); };
    assert(nv.processes =~= pv.processes) by { reveal(kernel_u_process_ownership_wf); reveal(new_container_publish_post_view); };
    assert(nv.pci_attached =~~= pv.pci_attached) by { reveal(kernel_u_process_ownership_wf); reveal(new_container_publish_post_view); };
    assert(nv.threads =~= pv.threads) by { reveal(kernel_u_thread_ownership_wf); reveal(new_container_publish_post_view); };
    assert(nv.endpoints =~= pv.endpoints) by { reveal(kernel_u_endpoint_ownership_wf); reveal(new_container_publish_post_view); };
    assert(nv.held_endpoints =~~= pv.held_endpoints) by { reveal(kernel_u_thread_ownership_wf); reveal(new_container_publish_post_view); };
    assert(nv =~~= pv) by { reveal(new_container_publish_post_view); };
}

/// Equal views of `b` and the same container publication, taken by a cpu of `b` in both states and creating the same container,
/// root process and cpu set from the same pages, give equal views of `b` afterwards.
pub proof fn new_container_publish_steps_from_equal_views_and_container_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_publish_step_pre(u1, cpu_id), new_container_publish_step(u1, n1, cpu_id),
        new_container_publish_step_pre(u2, cpu_id), new_container_publish_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewContainerPublish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewContainerPublish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerPublish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_container_publish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    new_container_publish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `new_container_publish_step_lr` preserves isolation.
pub proof fn new_container_publish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_publish_step_pre(old_u, cpu_id),
        new_container_publish_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    reveal(new_container_publish_step_pre); reveal(new_container_publish_step);
    reveal(kernel_u_container_root_created); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Finishing container creation on a cpu of `a` adds a thread to the root process of a child of a
/// container of `a`.
pub proof fn new_container_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_exit_step_pre(old_u, cpu_id),
        new_container_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_endpoint_ownership_wf);
}

/// The view of `b` after a container creation finish on a cpu of `b` that creates the thread `choice`: the caller's process, tables,
/// thread and endpoint locks are released, the cpu and both containers stay held, and the new thread joins the root process of the
/// child container, which lies in `b`.
#[verifier::opaque]
pub open spec fn new_container_finish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let record = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0;
    let (parent, child_ptr, new_ptr) = (thread.owning_prc, record.child_ctn->Some_0, choice->Thread_0);
    let root = v.containers[child_ptr].root_prc;
    let (parent_table, root_table) = (v.processes[parent].pt->Some_0, v.processes[root].pt->Some_0);
    let ep = match record.edp_idx { Some(i) => thread.edp_descriptors[i as int], None => None };
    let held = v.held_endpoints[thrd_ptr][record.edp_idx->Some_0 as int]->Some_0;
    let endpoint = EndpointU { owning_thrds: held.owning_thrds.insert((new_ptr, 0usize)), lock_state: LockStateU::Unlocked, ..held };
    let containers = v.containers;
    let processes = v.processes.insert(parent, ProcessU {
        lock_state: LockStateU::Unlocked, pt: Some(PageTableU {
            lock_state: parent_table.lock_state.without_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_unlocking_range(parent_table.pt_window_locks, record.range),
            ..parent_table
        }), ..v.processes[parent]
    }).insert(root, ProcessU {
        lock_state: LockStateU::Unlocked, pt: Some(PageTableU {
            lock_state: LockStateU::Unlocked, pt_window_locks: pagetable_window_locks_after_unlocking_range(root_table.pt_window_locks, record.range), ..root_table
        }), ..v.processes[root]
    });
    let new_thread = ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_ctn: child_ptr,
        owning_prc: root, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        edp_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { ep } else { None }),
        blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None, regs: record.regs,
        fp: if record.uses_fp { Some(fp_init_state()) } else { None }, syscall_progress: None, being_killed: false,
    };
    DomainView {
        containers: containers.insert(child_ptr, ContainerU {
            owned_thrds: containers[child_ptr].owned_thrds.insert(new_ptr),
            run_queues: containers[child_ptr].run_queues.update(cpu_id as int, containers[child_ptr].run_queues[cpu_id as int].push(new_ptr)), ..containers[child_ptr]
        }),
        processes: processes.insert(root, ProcessU { owned_thrds: processes[root].owned_thrds.push(new_ptr), ..processes[root] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, syscall_progress: None, ..thread })
            .insert(new_ptr, new_thread),
        endpoints: if ep is Some && v.endpoints.dom().contains(ep->Some_0) { v.endpoints.insert(ep->Some_0, endpoint) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom().insert(new_ptr), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == new_ptr { if i == 0 && ep is Some { Some(endpoint) } else { None } }
            else if ep is Some && v.threads[t].edp_descriptors[i] == ep { Some(endpoint) } else { v.held_endpoints[t][i] })), ..v
    }
}

/// The view of `b` after a container creation finish on a cpu of `b` is `new_container_finish_post_view` of its view before.
pub proof fn new_container_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_container_exit_step_pre(u, cpu_id), new_container_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_container_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewContainerFinish, u, n, cpu_id, b)),
{
    reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0];
    let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_ctn->Some_0;
    assert(in_domain(u, b, child)) by {
        reveal(kernel_u_container_tree_wf);
        assert(u.ctn_mp[child].uppertree_seq.contains(thread.owning_ctn));
        if thread.owning_ctn != b { assert(u.ctn_mp[thread.owning_ctn].uppertree_seq.contains(b)); }
    };
    let (nv, pv) = (domain_view(n, b), new_container_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewContainerFinish, u, n, cpu_id, b)));
    assert(nv.cpus =~= pv.cpus) by { reveal(new_container_finish_post_view); };
    assert(nv.containers =~= pv.containers) by { reveal(new_container_finish_post_view); };
    assert(nv.processes =~= pv.processes) by { reveal(new_container_finish_post_view); };
    assert(nv.pci_attached =~~= pv.pci_attached) by { reveal(new_container_finish_post_view); };
    assert(nv.threads =~= pv.threads) by { reveal(new_container_finish_post_view); };
    assert(nv.endpoints =~= pv.endpoints) by { reveal(new_container_finish_post_view); };
    assert(nv.held_endpoints =~~= pv.held_endpoints) by { reveal(new_container_finish_post_view); };
    assert(nv =~~= pv) by { reveal(new_container_finish_post_view); };
}

/// Equal views of `b` and the same container creation finish, taken by a cpu of `b` in both states and creating the same
/// thread, give equal views of `b` afterwards. The child container lies below the running thread's container, so in `b`.
pub proof fn new_container_finish_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_exit_step_pre(u1, cpu_id), new_container_exit_step(u1, n1, cpu_id),
        new_container_exit_step_pre(u2, cpu_id), new_container_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewContainerFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewContainerFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_container_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    new_container_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `new_container_finish_step_lr` preserves isolation.
pub proof fn new_container_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_exit_step_pre(old_u, cpu_id),
        new_container_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_ipc_transit_wf);
    assert(new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let thread = old_u.thrd_mp[thrd_ptr];
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    let child = origin->NewContainer_0.child_ctn->Some_0;
    assert(in_domain(old_u, a, child)) by {
        reveal(new_container_exit_step_pre);
        let container = thread.owning_ctn;
        assert(old_u.ctn_mp[child].uppertree_seq.contains(container));
        if container != a { assert(old_u.ctn_mp[container].uppertree_seq.contains(a)); }
    };
    if origin->NewContainer_0.edp_idx is Some && thread.edp_descriptors[origin->NewContainer_0.edp_idx->Some_0 as int] is Some {
        let i = origin->NewContainer_0.edp_idx->Some_0;
        reveal(new_container_exit_step_pre);
        assert(old_u.edp_mp[thread.edp_descriptors[i as int]->Some_0].owning_thrds.contains((thrd_ptr, i)));
    }
    let new_t = new_u.prc_mp[old_u.ctn_mp[child].root_prc].owned_thrds.last();
    assert(!old_u.thrd_mp.dom().contains(new_t) && new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom().insert(new_t));
    assert(new_u.thrd_mp[new_t].owning_ctn == child);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t) ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn);
    assert(new_u.edp_mp.dom() =~= old_u.edp_mp.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.edp_mp[e]] new_u.edp_mp[e].queue == old_u.edp_mp[e].queue
        && new_u.edp_mp[e].owning_ctn == old_u.edp_mp[e].owning_ctn);
    assert(forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) ==> old_u.edp_mp[e].owning_thrds.contains((t, i)) || t == new_t);
    assert(endpoint_iso(new_u, a, b));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The last child of the container of a cpu of `a`, which the child release step unlocks, lies in `a`.
proof fn new_container_released_child_in_domain(u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(a), steps_in_domain(u, cpu_id, a),
        new_container_child_release_step_pre(u, cpu_id),
    ensures
        in_domain(u, a, u.ctn_mp[u.cpu_arr[cpu_id as int].owning_ctn].children.last()),
        u.ctn_mp[a].subtree_set.contains(u.ctn_mp[u.cpu_arr[cpu_id as int].owning_ctn].children.last()),
{
    reveal(new_container_child_release_step_pre); reveal(kernel_u_cpu_ownership_wf);
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let children = u.ctn_mp[owner].children;
    let child = children.last();
    assert(u.ctn_mp[a].subtree_set.contains(child) && in_domain(u, a, child)) by {
        reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        assert(children[children.len() - 1] == child);
        assert(children.contains(child));
        assert(u.ctn_mp[child].uppertree_seq.contains(owner));
        if owner != a { assert(u.ctn_mp[owner].uppertree_seq.contains(a)); }
    };
}

/// Releasing the last child of the container of a cpu of `a`, which lies in `a`, leaves the view of `b` unchanged.
pub proof fn new_container_child_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_child_release_step_pre(old_u, cpu_id),
        new_container_child_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let child = old_u.ctn_mp[owner].children.last();
    assert(old_u.ctn_mp[a].subtree_set.contains(child)) by {
        reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        let children = old_u.ctn_mp[owner].children;
        assert(children[children.len() - 1] == child);
        assert(old_u.ctn_mp[child].uppertree_seq.contains(owner));
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
    };
}

/// Equal views of `b` and the same child release step, taken by a cpu of `b` in both states, give equal views of `b` afterwards:
/// the released child lies below the cpu's container, so in `b`.
pub proof fn new_container_child_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_child_release_step_pre(u1, cpu_id), new_container_child_release_step(u1, n1, cpu_id),
        new_container_child_release_step_pre(u2, cpu_id), new_container_child_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewContainerChildRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::NewContainerChildRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerChildRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let child = v.containers[cpu.owning_ctn].children.last();
        DomainView { containers: v.containers.insert(child, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[child] }), ..v }
    };
    crate::ni_kill_process::kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    new_container_released_child_in_domain(u1, cpu_id, b); new_container_released_child_in_domain(u2, cpu_id, b);
    assert(domain_view(u1, b).containers.dom().contains(u1.cpu_arr[cpu_id as int].owning_ctn)) by { reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `new_container_child_release_step_lr` preserves isolation.
pub proof fn new_container_child_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_child_release_step_pre(old_u, cpu_id),
        new_container_child_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The container creation result of a cpu of `b`, decided on the entry state `u1` and the state `m1` its second section starts
/// from, reads only the view of `b` in both: a cpu outside the view is owned by another container, so handing it over fails the
/// same way in both runs. A cpu not Running at entry returns CpuIdle (or the argument error) in both runs.
pub proof fn new_container_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, funding_page_count: usize,
    process_quota_4k: usize, transfer_cpu_id: CpuId, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
            &&& m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures
        new_container_syscall_result(u1, m1, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx)
            == new_container_syscall_result(u2, m2, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx),
{
    let cpu = u1.cpu_arr[cpu_id as int];
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(cpu)) by { reveal(kernel_u_cpu_ownership_wf); };
    if cpu.state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
            let mcpu = m1.cpu_arr[cpu_id as int];
            &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
            &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
            &&& thread.owning_ctn == cpu.owning_ctn && v1.containers.dom().contains(thread.owning_ctn)
            &&& v1.containers[thread.owning_ctn] == v2.containers[thread.owning_ctn]
            &&& w1.cpus[cpu_id as int] == Some(mcpu)
            &&& w1.threads.dom().contains(cpu.current_thrd->Some_0) && w1.threads[cpu.current_thrd->Some_0] == w2.threads[cpu.current_thrd->Some_0]
            &&& w1.processes.dom().contains(thread.owning_prc) && w1.processes[thread.owning_prc] == w2.processes[thread.owning_prc]
            &&& w1.containers.dom().contains(thread.owning_ctn) && w1.containers[thread.owning_ctn] == w2.containers[thread.owning_ctn]
            &&& transfer_cpu_id < NUM_CPUS ==> w1.cpus[transfer_cpu_id as int] == w2.cpus[transfer_cpu_id as int]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}
} // verus!
