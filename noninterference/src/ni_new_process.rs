use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*;
use crate::ni_thread_exit::{endpoint_holders_kept_implies_endpoint_iso_preserved, endpoint_gains_threads_of_holder_domain_implies_endpoint_iso_preserved};

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_process_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thread = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0];
    match label {
        StepLabel::NewProcessPublish => StepChoice::Process(new_u.prc_mp[thread.owning_prc].children.last(), thread.owning_ctn),
        StepLabel::NewProcessFinish => StepChoice::Thread(new_u.prc_mp[thread.syscall_progress->Some_0->Share4k_origin->NewProcess_0.child->Some_0].owned_thrds.last()),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn new_process_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering process creation on a cpu of `a` locks only objects of `a` and an endpoint its running
/// thread holds, and takes a free PCID of a container of `a`.
pub proof fn new_process_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, with_iommu: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_enter_step_pre(old_u, cpu_id, range, ep_idx, with_iommu),
        new_process_enter_step(old_u, new_u, cpu_id, range, regs, uses_fp, ep_idx, with_iommu),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_process_enter_step_pre); reveal(new_process_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same process creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The endpoint it locks is one the running thread holds, and the PCID it takes is the last free PCID of the running
/// thread's container, so the view of `b` holds both.
pub proof fn new_process_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4k, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, with_iommu: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_process_enter_step_pre(u1, cpu_id, range, ep_idx, with_iommu), new_process_enter_step(u1, n1, cpu_id, range, regs, uses_fp, ep_idx, with_iommu),
        new_process_enter_step_pre(u2, cpu_id, range, ep_idx, with_iommu), new_process_enter_step(u2, n2, cpu_id, range, regs, uses_fp, ep_idx, with_iommu),
        step_choice(StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index: ep_idx, with_iommu }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index: ep_idx, with_iommu }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index: ep_idx, with_iommu }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let container = v.containers[thread.owning_ctn];
        let progress = SyscallProgress::NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx: ep_idx, with_iommu, pcid: container.free_pcids.last(), child: None });
        let ep_ptr = thread.edp_descriptors[ep_idx->Some_0 as int]->Some_0;
        let endpoint = EndpointU { lock_state: locked, ..v.held_endpoints[thrd_ptr][ep_idx->Some_0 as int]->Some_0 };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { free_pcids: container.free_pcids.drop_last(), ..container }),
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
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_process_enter_step_lr` preserves isolation.
pub proof fn new_process_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, with_iommu: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_enter_step_pre(old_u, cpu_id, range, ep_idx, with_iommu),
        new_process_enter_step(old_u, new_u, cpu_id, range, regs, uses_fp, ep_idx, with_iommu),
    ensures isolated(new_u, a, b),
{
    reveal(new_process_enter_step_pre); reveal(new_process_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    endpoint_holders_kept_implies_endpoint_iso_preserved(old_u, new_u, a, b);
}

/// Entering `new_process_share_pcid` on a cpu of `a` locks only objects of `a` and records the PCID of a process of `a`.
pub proof fn new_process_share_pcid_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_share_pcid_enter_step_pre(old_u, cpu_id, range),
        new_process_share_pcid_enter_step(old_u, new_u, cpu_id, range, regs, uses_fp),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same `new_process_share_pcid` entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The PCID it records is that of the running thread's process, which the view of `b` holds.
pub proof fn new_process_share_pcid_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4k, regs: Registers, uses_fp: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_process_share_pcid_enter_step_pre(u1, cpu_id, range), new_process_share_pcid_enter_step(u1, n1, cpu_id, range, regs, uses_fp),
        new_process_share_pcid_enter_step_pre(u2, cpu_id, range), new_process_share_pcid_enter_step(u2, n2, cpu_id, range, regs, uses_fp),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let progress = SyscallProgress::NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx: None, with_iommu: false, pcid: process.pcid, child: None });
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                lock_state: locked, pt: Some(PageTableU {
                    lock_state: table.lock_state.with_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_locking_range(table.pt_window_locks, range, cpu_id), ..table
                }), ..process
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(progress), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_process_share_pcid_enter_step_lr` preserves isolation.
pub proof fn new_process_share_pcid_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_share_pcid_enter_step_pre(old_u, cpu_id, range),
        new_process_share_pcid_enter_step(old_u, new_u, cpu_id, range, regs, uses_fp),
    ensures isolated(new_u, a, b),
{
    reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Publishing a process on a cpu of `a` adds a child with empty tables to a container of `a` and changes
/// only that container, the running thread, and processes of that container.
pub proof fn new_process_publish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_publish_step_pre(old_u, cpu_id),
        new_process_publish_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
}

/// Equal views of `b` and the same process publication, taken by a cpu of `b` in both states and creating the same child,
/// give equal views of `b` afterwards. The child's PCID is the one the running thread's progress records, which the view of `b`
/// holds.
pub proof fn new_process_publish_steps_from_equal_views_and_process_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_process_publish_step_pre(u1, cpu_id), new_process_publish_step(u1, n1, cpu_id),
        new_process_publish_step_pre(u2, cpu_id), new_process_publish_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewProcessPublish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewProcessPublish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewProcessPublish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let (parent, ctn_ptr, child) = (thread.owning_prc, thread.owning_ctn, choice->Process_0);
        let record = thread.syscall_progress->Some_0->NewProcess_0;
        let ancestors = v.processes[parent].uppertree_seq.push(parent);
        let empty_table = PageTableU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(), mapping_1g: Map::empty(),
            pt_window_locks: Map::empty(), pci_functions: Map::empty(),
        };
        let cost: usize = if record.with_iommu { 5 } else { 3 };
        let origin = Share4kOrigin::NewProcess(NewProcessProgress { child: Some(child), ..record });
        let sharing = SyscallProgress::Share4k { source_range: record.range, target_range: record.range, shared: 0, directory: Map4kDirectory::None, origin };
        let container = v.containers[ctn_ptr];
        DomainView {
            containers: v.containers.insert(ctn_ptr, ContainerU {
                owned_prcs: container.owned_prcs.insert(child), ..container
            }),
            processes: Map::new(v.processes.dom().insert(child), |p: RwLockProcessPtr| if p == child {
                ProcessU {
                    lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false, pt: Some(empty_table),
                    it: if record.with_iommu { Some(empty_table) } else { None }, pcid: record.pcid, owning_ctn: ctn_ptr,
                    quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent), children: Seq::empty(),
                    depth: (v.processes[parent].depth + 1) as usize, uppertree_seq: ancestors, subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
                }
            } else {
                ProcessU {
                    lock_state: if p == parent { LockStateU::Unlocked } else { v.processes[p].lock_state },
                    children: if p == parent { v.processes[p].children.push(child) } else { v.processes[p].children },
                    subtree_set: if ancestors.contains(p) { v.processes[p].subtree_set.insert(child) } else { v.processes[p].subtree_set }, ..v.processes[p]
                }
            }),
            pci_attached: v.pci_attached.insert(child, Map::empty()),
            threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - cost) as usize, syscall_progress: Some(sharing), ..thread }), ..v
        }
    };
    let thrd_ptr = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let ctn_ptr = u1.thrd_mp[thrd_ptr].owning_ctn;
    let child = step_choice(StepLabel::NewProcessPublish, u1, n1, cpu_id, b)->Process_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).threads.dom().contains(thrd_ptr) && domain_view(u1, b).containers.dom().contains(ctn_ptr)) by {
        reveal(new_process_publish_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(u2, b).threads[thrd_ptr] == u1.thrd_mp[thrd_ptr] && domain_view(u2, b).containers[ctn_ptr] == u1.ctn_mp[ctn_ptr]);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::NewProcessPublish, u1, n1, cpu_id, b))) by {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::NewProcessPublish, u2, n2, cpu_id, b))) by {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    };
}

/// The step of `new_process_publish_step_lr` preserves isolation.
pub proof fn new_process_publish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_publish_step_pre(old_u, cpu_id),
        new_process_publish_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_process_publish_step_pre); reveal(new_process_publish_step); reveal(kernel_u_cpu_ownership_wf);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Finishing process creation on a cpu of `a` adds a thread to a child process of `a` that holds only an
/// endpoint the running thread holds.
pub proof fn new_process_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_exit_step_pre(old_u, cpu_id),
        new_process_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a process creation finish on a cpu of `b` that creates the thread `choice`: the caller's locks are
/// released, and the new thread joins the child process holding only the endpoint the progress records.
#[verifier::opaque]
pub open spec fn new_process_finish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let record = thread.syscall_progress->Some_0->Share4k_origin->NewProcess_0;
    let (parent, ctn_ptr, child_ptr, new_ptr) = (thread.owning_prc, thread.owning_ctn, record.child->Some_0, choice->Thread_0);
    let child = v.processes[child_ptr];
    let (parent_table, child_table) = (v.processes[parent].pt->Some_0, child.pt->Some_0);
    let ep = match record.edp_idx { Some(i) => thread.edp_descriptors[i as int], None => None };
    let held = v.held_endpoints[thrd_ptr][record.edp_idx->Some_0 as int]->Some_0;
    let endpoint = EndpointU { owning_thrds: held.owning_thrds.insert((new_ptr, 0usize)), lock_state: LockStateU::Unlocked, ..held };
    let container = v.containers[ctn_ptr];
    let processes = v.processes.insert(parent, ProcessU {
        pt: Some(PageTableU {
            lock_state: parent_table.lock_state.without_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_unlocking_range(parent_table.pt_window_locks, record.range),
            ..parent_table
        }), ..v.processes[parent]
    }).insert(child_ptr, ProcessU {
        lock_state: LockStateU::Unlocked, pt: Some(PageTableU {
            lock_state: LockStateU::Unlocked, pt_window_locks: pagetable_window_locks_after_unlocking_range(child_table.pt_window_locks, record.range), ..child_table
        }),
        it: match child.it { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None }, ..child
    });
    let new_thread = ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_ctn: ctn_ptr,
        owning_prc: child_ptr, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        edp_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { ep } else { None }),
        blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None, regs: record.regs,
        fp: if record.uses_fp { Some(fp_init_state()) } else { None }, syscall_progress: None, being_killed: false,
    };
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        containers: v.containers.insert(ctn_ptr, ContainerU {
            owned_thrds: container.owned_thrds.insert(new_ptr), run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(new_ptr)), ..container
        }),
        processes: processes.insert(child_ptr, ProcessU { owned_thrds: processes[child_ptr].owned_thrds.push(new_ptr), ..processes[child_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, syscall_progress: None, ..thread })
            .insert(new_ptr, new_thread),
        endpoints: if ep is Some && v.endpoints.dom().contains(ep->Some_0) { v.endpoints.insert(ep->Some_0, endpoint) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom().insert(new_ptr), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == new_ptr { if i == 0 && ep is Some { Some(endpoint) } else { None } }
            else if ep is Some && v.threads[t].edp_descriptors[i] == ep { Some(endpoint) } else { v.held_endpoints[t][i] })), ..v
    }
}

/// The view of `b` after a process creation finish on a cpu of `b` is `new_process_finish_post_view` of its view before.
pub proof fn new_process_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_process_exit_step_pre(u, cpu_id), new_process_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_process_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewProcessFinish, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= new_process_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewProcessFinish, u, n, cpu_id, b))) by {
        reveal(new_process_finish_post_view); reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
        reveal(kernel_u_thread_ownership_wf);
    };
}

/// Equal views of `b` and the same process creation finish, taken by a cpu of `b` in both states and creating the same
/// thread, give equal views of `b` afterwards.
pub proof fn new_process_finish_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_process_exit_step_pre(u1, cpu_id), new_process_exit_step(u1, n1, cpu_id),
        new_process_exit_step_pre(u2, cpu_id), new_process_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewProcessFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewProcessFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewProcessFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_process_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    new_process_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `new_process_finish_step_lr` preserves isolation.
pub proof fn new_process_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_process_exit_step_pre(old_u, cpu_id),
        new_process_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    reveal(kernel_u_ipc_transit_wf);
    assert(new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let thread = old_u.thrd_mp[thrd_ptr];
    let ep_idx = thread.syscall_progress->Some_0->Share4k_origin->NewProcess_0.edp_idx;
    if ep_idx is Some && thread.edp_descriptors[ep_idx->Some_0 as int] is Some {
        endpoint_gains_threads_of_holder_domain_implies_endpoint_iso_preserved(old_u, new_u, a, b, thread.edp_descriptors[ep_idx->Some_0 as int]->Some_0, thrd_ptr, ep_idx->Some_0);
    } else { endpoint_holders_kept_implies_endpoint_iso_preserved(old_u, new_u, a, b); }
}

/// The process creation result of a running cpu of `b` reads only the view of `b`.
pub proof fn new_process_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, ep_idx: Option<EndpointIdx>, with_iommu: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures new_process_syscall_result(u1, cpu_id, va, range, ep_idx, with_iommu) == new_process_syscall_result(u2, cpu_id, va, range, ep_idx, with_iommu),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
        &&& thread.owning_ctn == cpu.owning_ctn && v1.containers.dom().contains(thread.owning_ctn)
        &&& v1.containers[thread.owning_ctn] == v2.containers[thread.owning_ctn]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The `new_process_share_pcid` result of a running cpu of `b` reads only the view of `b`: the cpu, its running thread, and that
/// thread's process.
pub proof fn new_process_share_pcid_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures new_process_share_pcid_syscall_result(u1, cpu_id, va, range) == new_process_share_pcid_syscall_result(u2, cpu_id, va, range),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
