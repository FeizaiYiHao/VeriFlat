use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_container_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thread = old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0];
    let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_container->Some_0;
    match label {
        StepLabel::NewContainerFinish => StepChoice::Thread(new_u.process_map[old_u.container_map[child].root_process].owned_threads.last()),
        StepLabel::NewContainerPublish => {
            let created = new_u.container_map[thread.owning_container].children.last();
            StepChoice::ContainerCreated(created, new_u.container_map[created].root_process, new_u.container_map[created].cpu_set,
                old_u.container_map[thread.owning_container].owned_pages.difference(new_u.container_map[thread.owning_container].owned_pages))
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

/// Entering container creation on a cpu of `a` locks only objects of `a`.
pub proof fn new_container_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_enter_step_pre(old_u, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(old_u, new_u, cpu_id, range, funding, process_quota, transfer_cpu, regs, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same container creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The endpoint it locks is one the running thread holds, so the view of `b` holds it.
pub proof fn new_container_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4K, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_enter_step_pre(u1, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(u1, n1, cpu_id, range, funding, process_quota, transfer_cpu, regs, ep_idx),
        new_container_enter_step_pre(u2, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(u2, n2, cpu_id, range, funding, process_quota, transfer_cpu, regs, ep_idx),
        step_choice(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, endpoint_index: ep_idx }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, endpoint_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, endpoint_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thread->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_proc];
        let table = process.pagetable->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let progress = SyscallProgress::NewContainer(NewContainerProgress { range, funding, process_quota, transfer_cpu, regs, endpoint_index: ep_idx, child_container: None });
        let ep_ptr = thread.endpoint_descriptors[ep_idx->Some_0 as int]->Some_0;
        let endpoint = EndpointU { lock_state: locked, ..v.held_endpoints[thrd_ptr][ep_idx->Some_0 as int]->Some_0 };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            containers: v.containers.insert(thread.owning_container, ContainerU {
                lock_state: locked, lock_process_owner: Some(LockOwnerId::Some(process.depth)), cpu_set_lock: locked, ..v.containers[thread.owning_container]
            }),
            processes: v.processes.insert(thread.owning_proc, ProcessU {
                lock_state: locked, pagetable: Some(PageTableU {
                    lock_state: table.lock_state.with_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_locking_range(table.pagetable_window_locks, range, cpu_id), ..table
                }), ..process
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(progress), ..thread }),
            endpoints: if ep_idx is Some && v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, endpoint) } else { v.endpoints },
            held_endpoints: if ep_idx is Some {
                Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                    |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(endpoint) } else { v.held_endpoints[t][i] }))
            } else { v.held_endpoints }, ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_container_enter_step_lr` preserves isolation.
pub proof fn new_container_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, funding: usize, process_quota: usize, transfer_cpu: CpuId, regs: Registers, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_container_enter_step_pre(old_u, cpu_id, range, funding, process_quota, transfer_cpu, ep_idx),
        new_container_enter_step(old_u, new_u, cpu_id, range, funding, process_quota, transfer_cpu, regs, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(new_container_enter_step_pre); reveal(new_container_enter_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.container_map.dom() =~= old_u.container_map.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.container_map[c]] new_u.container_map[c].subtree_set == old_u.container_map[c].subtree_set);
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] new_u.endpoint_map[e].owning_threads == old_u.endpoint_map[e].owning_threads
        && new_u.endpoint_map[e].queue == old_u.endpoint_map[e].queue && new_u.endpoint_map[e].owning_container == old_u.endpoint_map[e].owning_container);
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
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
    let thread = v.threads[thrd_ptr];
    let record = thread.syscall_progress->Some_0->NewContainer_0;
    let parent = thread.owning_container;
    let (child, process, cpu_set, moved) = (choice->ContainerCreated_0, choice->ContainerCreated_1, choice->ContainerCreated_2, choice->ContainerCreated_3);
    let ancestors = v.containers[parent].uppertree_seq.push(parent);
    let origin = Share4kOrigin::NewContainer(NewContainerProgress { child_container: Some(child), ..record });
    let sharing = SyscallProgress::Share4k { source_range: record.range, target_range: record.range, shared: 0, directory: Mmap4kDirectory::None, origin };
    let transfer = record.transfer_cpu;
    DomainView {
        containers: Map::new(v.containers.dom().insert(child), |c: RwLockContainerPtr| if c == child {
            ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, lock_process_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors,
                subtree_set: Set::empty(), root_process: process, owned_processes: set![process], owned_threads: Set::empty(), owned_endpoints: Set::empty(), owned_pages: moved,
                parent: Some(parent), depth: (v.containers[parent].depth + 1) as usize, scheduler: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
                cpu_set, cpu_set_lock: LockStateU::Unlocked, cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false),
                free_pcids: Set::range(1usize, PCID_MAX).remove(1usize), pcid_allocator_lock: LockStateU::Unlocked,
                quota_4k: (record.funding - record.process_quota) as usize, quota_2m: 0, quota_1g: 0, killed: false, cpu_set_killed: false,
            }
        } else {
            ContainerU {
                children: if c == parent { v.containers[c].children.push(child) } else { v.containers[c].children },
                subtree_set: if ancestors.contains(c) { v.containers[c].subtree_set.insert(child) } else { v.containers[c].subtree_set },
                owned_pages: if c == parent { v.containers[c].owned_pages.difference(moved) } else { v.containers[c].owned_pages },
                cpu_set_lock: if c == parent { LockStateU::Unlocked } else { v.containers[c].cpu_set_lock },
                ..v.containers[c]
            }
        }),
        processes: v.processes.insert(process, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
            pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pagetable_window_locks: Map::empty(), pci_functions: Map::empty() }),
            iommu_table: None, pcid: 1usize, owning_container: child, quota_4k: record.process_quota, quota_2m: 0, quota_1g: 0,
            parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
        }),
        pci_attached: v.pci_attached.insert(process, Map::empty()),
        threads: v.threads.insert(thrd_ptr, ThreadU {
            quota_4k: (thread.quota_4k - 8 - record.funding) as usize, quota_2m: (thread.quota_2m - 2) as usize, syscall_progress: Some(sharing), ..thread
        }),
        cpus: v.cpus.update(transfer as int, Some(CpuU { lock_state: LockStateU::Unlocked, owning_container: child, ..v.cpus[transfer as int]->Some_0 })),
        ..v
    }
}

/// The view of `b` after a container publication on a cpu of `b` is `new_container_publish_post_view` of its view before.
pub proof fn new_container_publish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_container_publish_step_pre(u, cpu_id), new_container_publish_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_container_publish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewContainerPublish, u, n, cpu_id, b)),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created); reveal(kernel_u_cpu_ownership_wf);
    let thrd_ptr = u.cpu_array[cpu_id as int].current_thread->Some_0;
    let parent = u.thread_map[thrd_ptr].owning_container;
    let choice = step_choice(StepLabel::NewContainerPublish, u, n, cpu_id, b);
    let child = choice->ContainerCreated_0;
    let ancestors = u.container_map[parent].uppertree_seq.push(parent);
    assert(ancestors.contains(b)) by {
        reveal(kernel_u_container_tree_wf);
        if parent != b { assert(u.container_map[parent].uppertree_seq.contains(b)); }
    };
    assert(n.container_map[parent].owned_pages =~= u.container_map[parent].owned_pages.difference(choice->ContainerCreated_3));
    assert(n.container_map[b].subtree_set =~= u.container_map[b].subtree_set.insert(child));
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
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_publish_step_pre(u1, cpu_id), new_container_publish_step(u1, n1, cpu_id),
        new_container_publish_step_pre(u2, cpu_id), new_container_publish_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewContainerPublish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewContainerPublish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerPublish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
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
        new_container_finish_step_pre(old_u, cpu_id),
        new_container_finish_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(new_container_finish_step_pre); reveal(new_container_finish_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_endpoint_ownership_wf);
}

/// The view of `b` after a container creation finish on a cpu of `b` that creates the thread `choice`: the caller's locks are
/// released, and the new thread joins the root process of the child container, which lies in `b`.
#[verifier::opaque]
pub open spec fn new_container_finish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = v.threads[thrd_ptr];
    let record = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0;
    let (parent, ctn_ptr, child_ptr, new_ptr) = (thread.owning_proc, thread.owning_container, record.child_container->Some_0, choice->Thread_0);
    let root = v.containers[child_ptr].root_process;
    let (parent_table, root_table) = (v.processes[parent].pagetable->Some_0, v.processes[root].pagetable->Some_0);
    let ep = match record.endpoint_index { Some(i) => thread.endpoint_descriptors[i as int], None => None };
    let held = v.held_endpoints[thrd_ptr][record.endpoint_index->Some_0 as int]->Some_0;
    let endpoint = EndpointU { owning_threads: held.owning_threads.insert((new_ptr, 0usize)), lock_state: LockStateU::Unlocked, ..held };
    let containers = v.containers.insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, lock_process_owner: None, ..v.containers[ctn_ptr] })
        .insert(child_ptr, ContainerU { lock_state: LockStateU::Unlocked, lock_process_owner: None, ..v.containers[child_ptr] });
    let processes = v.processes.insert(parent, ProcessU {
        lock_state: LockStateU::Unlocked, pagetable: Some(PageTableU {
            lock_state: parent_table.lock_state.without_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_unlocking_range(parent_table.pagetable_window_locks, record.range),
            ..parent_table
        }), ..v.processes[parent]
    }).insert(root, ProcessU {
        lock_state: LockStateU::Unlocked, pagetable: Some(PageTableU {
            lock_state: LockStateU::Unlocked, pagetable_window_locks: pagetable_window_locks_after_unlocking_range(root_table.pagetable_window_locks, record.range), ..root_table
        }), ..v.processes[root]
    });
    let new_thread = ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_container: child_ptr,
        owning_proc: root, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        endpoint_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { ep } else { None }),
        blocking_endpoint_ptr: None, ipc_payload: IPCPayLoad::Empty, pager_endpoint_index: None, error_code: None, regs: record.regs,
        syscall_progress: None, killed: false,
    };
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        containers: containers.insert(child_ptr, ContainerU {
            owned_threads: containers[child_ptr].owned_threads.insert(new_ptr),
            scheduler: containers[child_ptr].scheduler.update(cpu_id as int, containers[child_ptr].scheduler[cpu_id as int].push(new_ptr)), ..containers[child_ptr]
        }),
        processes: processes.insert(root, ProcessU { owned_threads: processes[root].owned_threads.push(new_ptr), ..processes[root] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, syscall_progress: None, ..thread })
            .insert(new_ptr, new_thread),
        endpoints: if ep is Some && v.endpoints.dom().contains(ep->Some_0) { v.endpoints.insert(ep->Some_0, endpoint) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom().insert(new_ptr), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == new_ptr { if i == 0 && ep is Some { Some(endpoint) } else { None } }
            else if ep is Some && v.threads[t].endpoint_descriptors[i] == ep { Some(endpoint) } else { v.held_endpoints[t][i] })), ..v
    }
}

/// The view of `b` after a container creation finish on a cpu of `b` is `new_container_finish_post_view` of its view before.
pub proof fn new_container_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_container_finish_step_pre(u, cpu_id), new_container_finish_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_container_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewContainerFinish, u, n, cpu_id, b)),
{
    reveal(new_container_finish_step_pre); reveal(new_container_finish_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0];
    let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_container->Some_0;
    assert(in_domain(u, b, child)) by {
        reveal(kernel_u_container_tree_wf);
        assert(u.container_map[child].uppertree_seq.contains(thread.owning_container));
        if thread.owning_container != b { assert(u.container_map[thread.owning_container].uppertree_seq.contains(b)); }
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
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_container_finish_step_pre(u1, cpu_id), new_container_finish_step(u1, n1, cpu_id),
        new_container_finish_step_pre(u2, cpu_id), new_container_finish_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewContainerFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewContainerFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewContainerFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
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
        new_container_finish_step_pre(old_u, cpu_id),
        new_container_finish_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_container_finish_step_pre); reveal(new_container_finish_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_ipc_transit_wf);
    assert(new_u.container_map.dom() =~= old_u.container_map.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.container_map[c]] new_u.container_map[c].subtree_set == old_u.container_map[c].subtree_set);
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let origin = thread.syscall_progress->Some_0->Share4k_origin;
    let child = origin->NewContainer_0.child_container->Some_0;
    assert(in_domain(old_u, a, child)) by {
        reveal(new_container_finish_step_pre);
        let container = thread.owning_container;
        assert(old_u.container_map[child].uppertree_seq.contains(container));
        if container != a { assert(old_u.container_map[container].uppertree_seq.contains(a)); }
    };
    if origin->NewContainer_0.endpoint_index is Some && thread.endpoint_descriptors[origin->NewContainer_0.endpoint_index->Some_0 as int] is Some {
        let i = origin->NewContainer_0.endpoint_index->Some_0;
        reveal(new_container_finish_step_pre);
        assert(old_u.endpoint_map[thread.endpoint_descriptors[i as int]->Some_0].owning_threads.contains((thrd_ptr, i)));
    }
    let new_t = new_u.process_map[old_u.container_map[child].root_process].owned_threads.last();
    assert(!old_u.thread_map.dom().contains(new_t) && new_u.thread_map.dom() =~= old_u.thread_map.dom().insert(new_t));
    assert(new_u.thread_map[new_t].owning_container == child);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] old_u.thread_map.dom().contains(t) ==> new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] new_u.endpoint_map[e].queue == old_u.endpoint_map[e].queue
        && new_u.endpoint_map[e].owning_container == old_u.endpoint_map[e].owning_container);
    assert(forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.endpoint_map[e].owning_threads.contains((t, i))]
        new_u.endpoint_map.dom().contains(e) && new_u.endpoint_map[e].owning_threads.contains((t, i)) ==> old_u.endpoint_map[e].owning_threads.contains((t, i)) || t == new_t);
    assert(endpoint_iso(new_u, a, b));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The container creation result of a running cpu of `b` reads only the view of `b`: a cpu outside the view
/// is owned by another container, so handing it over fails the same way in both states.
pub proof fn new_container_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures
        new_container_syscall_result(u1, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx)
            == new_container_syscall_result(u2, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thread = u1.thread_map[cpu.current_thread->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thread->Some_0) && v1.threads[cpu.current_thread->Some_0] == v2.threads[cpu.current_thread->Some_0]
        &&& v1.processes.dom().contains(thread.owning_proc) && v1.processes[thread.owning_proc] == v2.processes[thread.owning_proc]
        &&& thread.owning_container == cpu.owning_container && v1.containers.dom().contains(thread.owning_container)
        &&& v1.containers[thread.owning_container] == v2.containers[thread.owning_container]
        &&& transfer_cpu_id < NUM_CPUS ==> v1.cpus[transfer_cpu_id as int] == v2.cpus[transfer_cpu_id as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
