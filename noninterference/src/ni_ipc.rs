use vstd::prelude::*;
use crate::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_caller_pcid_spec::*, syscall_ipc_page_fault_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_spec::*};

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn ipc_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::IpcReplyDanglingReclaimed => ipc_reply_dangling_reclaimed_choice(old_u, new_u),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn ipc_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
    match label {
        StepLabel::IpcRendezvous { channel_index, waiting_state, payload } => {
            let peer_ptr = u1.endpoint_map[thread.endpoint_descriptors[channel_index as int]->Some_0].queue[0];
            let sent = if waiting_state is SENDING { payload } else { u1.thread_map[peer_ptr].ipc_payload };
            &&& u1.thread_map[peer_ptr] == u2.thread_map[peer_ptr]
            &&& sent matches IpcPayload::Cpu { cpu_id: transfer } ==> u1.cpu_array[transfer as int] == u2.cpu_array[transfer as int]
            &&& sent is Pci ==> u1.process_map[u1.thread_map[peer_ptr].owning_proc] == u2.process_map[u1.thread_map[peer_ptr].owning_proc]
        },
        StepLabel::IpcEndpointFinish => {
            let progress = thread.syscall_progress->Some_0;
            let peer = u1.thread_map[progress->IpcEndpoint_peer];
            let source_endpoint = peer.endpoint_descriptors[peer.ipc_payload->Endpoint_endpoint_index as int]->Some_0;
            &&& peer == u2.thread_map[progress->IpcEndpoint_peer]
            &&& progress->IpcEndpoint_caller_sends ==> u1.container_map[peer.owning_container] == u2.container_map[peer.owning_container]
            &&& !progress->IpcEndpoint_caller_sends ==> u1.endpoint_map[source_endpoint] == u2.endpoint_map[source_endpoint]
        },
        StepLabel::IpcPagesEnter { channel_index, .. } => {
            let peer_ptr = u1.endpoint_map[thread.endpoint_descriptors[channel_index as int]->Some_0].queue[0];
            u1.thread_map[peer_ptr] == u2.thread_map[peer_ptr]
        },
        StepLabel::IpcPagesLockTables { .. } => u1.thread_map[thread.syscall_progress->Some_0->IpcPages_peer] == u2.thread_map[thread.syscall_progress->Some_0->IpcPages_peer],
        StepLabel::IpcPagesCheck { .. } => {
            let peer_ptr = thread.syscall_progress->Some_0->IpcPages_peer;
            let peer = u1.thread_map[peer_ptr];
            &&& u2.thread_map.dom().contains(peer_ptr) && peer == u2.thread_map[peer_ptr]
            &&& u1.process_map[peer.owning_proc] == u2.process_map[peer.owning_proc]
            &&& u1.container_map[peer.owning_container] == u2.container_map[peer.owning_container]
        },
        StepLabel::IpcPagesDowngrade | StepLabel::IpcPagesUnlockTables => {
            let peer_ptr = thread.syscall_progress->Some_0->Share4k_origin->IpcPages_peer;
            u1.thread_map[peer_ptr] == u2.thread_map[peer_ptr]
        },
        _ => true,
    }
}

/// Blocking a running thread of `a` on an endpoint it holds leaves the view of `b` unchanged.
pub proof fn ipc_block_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_block_step_pre(old_u, cpu_id, ep_idx, waiting_state),
        ipc_block_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step);
    reveal(kernel_u_ipc_block_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
}

/// Equal views of `b` and the same blocking step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_block_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload,
    flushed_default_pcid: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_block_step_pre(u1, cpu_id, ep_idx, waiting_state), ipc_block_step(u1, n1, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
        ipc_block_step_pre(u2, cpu_id, ep_idx, waiting_state), ipc_block_step(u2, n2, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
        step_choice(StepLabel::IpcBlock { channel_index: ep_idx, waiting_state, payload, flushed_default_pcid }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcBlock { channel_index: ep_idx, waiting_state, payload, flushed_default_pcid }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcBlock { channel_index: ep_idx, waiting_state, payload, flushed_default_pcid }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step);
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thread->Some_0;
        let thread = v.threads[thrd_ptr];
        let ep_ptr = thread.endpoint_descriptors[ep_idx as int]->Some_0;
        let endpoint = v.held_endpoints[thrd_ptr][ep_idx as int]->Some_0;
        let new_ep = EndpointU {
            queue: endpoint.queue.push(thrd_ptr),
            queue_state: if endpoint.queue.len() == 0 {
                match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
            } else { endpoint.queue_state }, ..endpoint
        };
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { state: waiting_state, blocking_endpoint_ptr: Some(ep_ptr), ipc_payload: payload, ..thread }),
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_ipc_block_changed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_ipc_block_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_block_step_lr` preserves isolation.
pub proof fn ipc_block_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_block_step_pre(old_u, cpu_id, ep_idx, waiting_state),
        ipc_block_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step);
    reveal(kernel_u_ipc_block_changed);
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let ep_ptr = old_u.thread_map[thrd_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    let container = old_u.thread_map[thrd_ptr].owning_container;
    assert(in_domain(old_u, a, container) && !in_domain(old_u, b, container)) by { reveal(kernel_u_cpu_ownership_wf); };
    assert(old_u.endpoint_map[ep_ptr].owning_threads.contains((thrd_ptr, ep_idx))) by { reveal(kernel_u_endpoint_ownership_wf); };
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] t != thrd_ptr ==> new_u.thread_map[t].state == old_u.thread_map[t].state);
    assert(!(new_u.thread_map[thrd_ptr].state is IPC_TRANSIT));
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] new_u.endpoint_map[e].owning_threads == old_u.endpoint_map[e].owning_threads);
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int| #![trigger new_u.endpoint_map[e].owning_threads.contains((t, i)), new_u.endpoint_map[e].queue[j]]
        new_u.endpoint_map.dom().contains(e) && new_u.endpoint_map[e].owning_threads.contains((t, i)) && 0 <= j < new_u.endpoint_map[e].queue.len() implies {
            &&& in_domain(new_u, a, new_u.thread_map[t].owning_container) ==> !in_domain(new_u, b, new_u.thread_map[new_u.endpoint_map[e].queue[j]].owning_container)
            &&& in_domain(new_u, b, new_u.thread_map[t].owning_container) ==> !in_domain(new_u, a, new_u.thread_map[new_u.endpoint_map[e].queue[j]].owning_container)
        } by {
        if e == ep_ptr && j == old_u.endpoint_map[e].queue.len() {
            assert(new_u.endpoint_map[e].queue[j] == thrd_ptr);
            assert(old_u.endpoint_map[e].owning_threads.contains((t, i)));
        } else {
            assert(new_u.endpoint_map[e].queue[j] == old_u.endpoint_map[e].queue[j]);
        }
    };
    assert(endpoint_iso(new_u, a, b));
    assert(inflight_iso(new_u, a, b) && inflight_iso(new_u, b, a));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A rendezvous of a running thread of `a` with the queue head of an endpoint it holds touches only that
/// endpoint, the head, which is outside `b`, a cpu moving between the head's container and `a`, and a PCI
/// function moving between the processes of the thread and the head, which no process of `b` owns, together with
/// the DID of the sender's IOMMU table, so it leaves the view of `b` unchanged.
pub proof fn ipc_rendezvous_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_rendezvous_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload),
        ipc_rendezvous_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_pci_ownership_wf);
}

/// The view of `b` after a rendezvous taken by a cpu of `b`, from its view `v` before the step and `inputs`
/// (`ipc_rendezvous_post_view_inputs`): the peer, the handed-over cpu, the peer's process for a PCI handover, the new DID of a
/// PCI sender in `b`, and the caller's result.
#[verifier::opaque]
pub open spec fn ipc_rendezvous_post_view(v: DomainView, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload,
    inputs: (ThreadU, Option<CpuU>, Option<ProcessU>, Option<Option<VtdDomainId>>, RetValueType)) -> DomainView {
    let (peer, xcpu, pproc, did, result) = inputs;
    let caller_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
    let caller = v.threads[caller_ptr];
    let ep_ptr = caller.endpoint_descriptors[ep_idx as int]->Some_0;
    let endpoint = v.held_endpoints[caller_ptr][ep_idx as int]->Some_0;
    let peer_ptr = endpoint.queue[0];
    let new_ep = EndpointU { queue: endpoint.queue.skip(1), ..endpoint };
    let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
    let pc = v.containers[peer.owning_container];
    let new_peer = ThreadU {
        state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(ipc_peer_result(payload, result, peer.state)), ..peer
    };
    let transfer = if payload is Cpu && result is Success { Some((payload->Cpu_cpu_id, peer.owning_container)) }
        else if payload is ReceiveCpu && result is SuccessUsize { Some((result->SuccessUsize_value, caller.owning_container)) } else { None };
    let pci = payload is Pci && result is Success;
    let bdf = (payload->Pci_bus as usize, payload->Pci_dev as usize, payload->Pci_fun as usize);
    let (s, r) = if waiting_state is SENDING { (caller.owning_proc, peer.owning_proc) } else { (peer.owning_proc, caller.owning_proc) };
    let (sp, rp) = if waiting_state is SENDING { (v.processes[s], pproc->Some_0) } else { (pproc->Some_0, v.processes[r]) };
    let new_sp = ProcessU {
        iommu_table: match sp.iommu_table { Some(t) => Some(PageTableU { did: did->Some_0, ..t }), None => None },
        pagetable: Some(PageTableU { pci_functions: sp.pagetable->Some_0.pci_functions.remove(bdf), ..sp.pagetable->Some_0 }), ..sp
    };
    let new_rp = ProcessU { pagetable: Some(PageTableU { pci_functions: rp.pagetable->Some_0.pci_functions.insert(bdf, 0), ..rp.pagetable->Some_0 }), ..rp };
    let ps = if pci && v.processes.dom().contains(s) { v.processes.insert(s, new_sp) } else { v.processes };
    let attached = if pci && v.pci_attached.dom().contains(s) { v.pci_attached.insert(s, v.pci_attached[s].remove(bdf)) } else { v.pci_attached };
    DomainView {
        containers: if v.containers.dom().contains(peer.owning_container) {
            v.containers.insert(peer.owning_container, ContainerU { scheduler: pc.scheduler.update(wake_cpu as int, pc.scheduler[wake_cpu as int].push(peer_ptr)), ..pc })
        } else { v.containers },
        processes: if pci && ps.dom().contains(r) { ps.insert(r, new_rp) } else { ps },
        pci_attached: if pci && attached.dom().contains(r) { attached.insert(r, attached[r].insert(bdf, false)) } else { attached },
        threads: if v.threads.dom().contains(peer_ptr) { v.threads.insert(peer_ptr, new_peer) } else { v.threads },
        endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
            |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
        cpus: Seq::new(NUM_CPUS as nat, |i: int| match transfer {
            Some((x, rc)) => if i == x { if v.containers.dom().contains(rc) { Some(CpuU { owning_container: rc, ..xcpu->Some_0 }) } else { None } } else { v.cpus[i] },
            None => v.cpus[i],
        }), ..v
    }
}

/// The objects a rendezvous from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the peer, the handed-over cpu,
/// the peer's process for a PCI handover, the new DID of a PCI sender in `b`, and the caller's result.
pub open spec fn ipc_rendezvous_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload,
    b: RwLockContainerPtr) -> (ThreadU, Option<CpuU>, Option<ProcessU>, Option<Option<VtdDomainId>>, RetValueType) {
    let thread = u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0];
    let peer_ptr = u.endpoint_map[thread.endpoint_descriptors[ep_idx as int]->Some_0].queue[0];
    let result = ipc_rendezvous_result(u, cpu_id, ep_idx, waiting_state, payload);
    let xcpu = match ipc_cpu_transfer(u, cpu_id, ep_idx, payload, result) { Some((x, _)) => Some(u.cpu_array[x as int]), None => None };
    let pproc = if payload is Pci && result is Success { Some(u.process_map[u.thread_map[peer_ptr].owning_proc]) } else { None };
    let did = match ipc_pci_transfer(u, cpu_id, ep_idx, waiting_state, payload, result) {
        Some((_, s, _)) => if domain_view(u, b).processes.dom().contains(s) && u.process_map[s].iommu_table is Some { Some(n.process_map[s].iommu_table->Some_0.did) } else { None },
        None => None,
    };
    (u.thread_map[peer_ptr], xcpu, pproc, did, result)
}

/// The view of `b` after a rendezvous taken by a cpu of `b` is `ipc_rendezvous_post_view` of its view before.
pub proof fn ipc_rendezvous_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState,
    payload: IpcPayload, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_rendezvous_step_pre(u, cpu_id, ep_idx, waiting_state, payload), ipc_rendezvous_step(u, n, cpu_id, ep_idx, waiting_state, payload),
    ensures
        domain_view(n, b) == ipc_rendezvous_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, payload,
            ipc_rendezvous_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, payload, b)),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    assert(domain_view(n, b) =~~= ipc_rendezvous_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, payload,
        ipc_rendezvous_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, payload, b))) by {
        reveal(ipc_rendezvous_post_view); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(kernel_u_ipc_rendezvous_changed);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_pci_ownership_wf);
    };
}

/// Equal views of `b` and the same rendezvous, taken by a cpu of `b` in both states with the same peer, handed-over cpu, and,
/// for a PCI handover, peer process, give equal views of `b` afterwards. A PCI sender of `b` re-anchors its IOMMU table at the
/// least remaining attached function of its own, which its view fixes.
pub proof fn ipc_rendezvous_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_rendezvous_step_pre(u1, cpu_id, ep_idx, waiting_state, payload), ipc_rendezvous_step(u1, n1, cpu_id, ep_idx, waiting_state, payload),
        ipc_rendezvous_step_pre(u2, cpu_id, ep_idx, waiting_state, payload), ipc_rendezvous_step(u2, n2, cpu_id, ep_idx, waiting_state, payload),
        step_choice(StepLabel::IpcRendezvous { channel_index: ep_idx, waiting_state, payload }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::IpcRendezvous { channel_index: ep_idx, waiting_state, payload }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcRendezvous { channel_index: ep_idx, waiting_state, payload }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    let ep_ptr = u1.thread_map[caller_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    let bdf = (payload->Pci_bus as usize, payload->Pci_dev as usize, payload->Pci_fun as usize);
    let i1 = ipc_rendezvous_post_view_inputs(u1, n1, cpu_id, ep_idx, waiting_state, payload, b);
    let i2 = ipc_rendezvous_post_view_inputs(u2, n2, cpu_id, ep_idx, waiting_state, payload, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr] && domain_view(u2, b).held_endpoints[caller_ptr][ep_idx as int] == Some(u1.endpoint_map[ep_ptr])) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
    };
    assert(i1 == i2) by {
        assert(ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload) == ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload)) by {
            ipc_rendezvous_result_oc(u1, u2, cpu_id, ep_idx, waiting_state, payload, b);
        };
        assert(i1.0 == i2.0 && i1.1 == i2.1 && i1.2 == i2.2 && i1.4 == i2.4
            && ipc_pci_transfer(u1, cpu_id, ep_idx, waiting_state, payload, ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload))
                == ipc_pci_transfer(u2, cpu_id, ep_idx, waiting_state, payload, ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload))) by {
            reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
        };
        let pci = ipc_pci_transfer(u1, cpu_id, ep_idx, waiting_state, payload, ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload));
        if pci is Some && domain_view(u1, b).processes.dom().contains(pci->Some_0.1) {
            let sender = pci->Some_0.1;
            let fs = u1.process_map[sender].pagetable->Some_0.pci_functions;
            let att1 = domain_view(u1, b).pci_attached[sender];
            let att2 = domain_view(u2, b).pci_attached[sender];
            let d1 = n1.process_map[sender].iommu_table->Some_0.did;
            let d2 = n2.process_map[sender].iommu_table->Some_0.did;
            assert(domain_view(u2, b).processes[sender] == u1.process_map[sender]);
            if u1.process_map[sender].iommu_table is Some {
                assert(u1.process_map[sender].pagetable is Some && fs.dom().contains(bdf)) by { reveal(kernel_u_ipc_rendezvous_changed); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); };
                assert(att1 == att2 && att1[bdf] == u1.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int]
                    && att2[bdf] == u2.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int]);
                assert(d1 == d2) by {
                    reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_pci_ownership_wf);
                    if d1 is Some && u1.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && u1.process_map[sender].iommu_table->Some_0.did == Some(pci_bdf_flat_index(bdf.0, bdf.1, bdf.2)) {
                        let a = pci_bdf_of_did(d1->Some_0);
                        assert(pci_bdf_valid(a.0, a.1, a.2) && pci_bdf_flat_index(a.0, a.1, a.2) == d1->Some_0) by (nonlinear_arith) requires vtd_domain_id_valid(d1->Some_0), a == pci_bdf_of_did(d1->Some_0);
                        assert(fs.dom().contains(a) && att1[a] == att2[a] && u2.iommu_root_table.owners[a.0 as int][a.1 as int][a.2 as int] == Some(sender));
                    }
                    if d2 is Some && u2.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && u2.process_map[sender].iommu_table->Some_0.did == Some(pci_bdf_flat_index(bdf.0, bdf.1, bdf.2)) {
                        let a = pci_bdf_of_did(d2->Some_0);
                        assert(pci_bdf_valid(a.0, a.1, a.2) && pci_bdf_flat_index(a.0, a.1, a.2) == d2->Some_0) by (nonlinear_arith) requires vtd_domain_id_valid(d2->Some_0), a == pci_bdf_of_did(d2->Some_0);
                        assert(fs.dom().contains(a) && att1[a] == att2[a] && u1.iommu_root_table.owners[a.0 as int][a.1 as int][a.2 as int] == Some(sender));
                    }
                };
            }
        }
    };
    ipc_rendezvous_step_implies_domain_view_is_post_view(u1, n1, cpu_id, ep_idx, waiting_state, payload, b);
    ipc_rendezvous_step_implies_domain_view_is_post_view(u2, n2, cpu_id, ep_idx, waiting_state, payload, b);
}

/// The step of `ipc_rendezvous_step_lr` preserves isolation.
pub proof fn ipc_rendezvous_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_rendezvous_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload),
        ipc_rendezvous_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(kernel_u_ipc_rendezvous_changed);
    let caller_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let ep_ptr = old_u.thread_map[caller_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    let peer_ptr = old_u.endpoint_map[ep_ptr].queue[0];
    assert(new_u.container_map.dom() =~= old_u.container_map.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.container_map[c]] new_u.container_map[c].subtree_set == old_u.container_map[c].subtree_set);
    assert(new_u.process_map.dom() =~= old_u.process_map.dom());
    assert(forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> {
        &&& new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
        &&& (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some)
        &&& new_u.process_map[p].pagetable->Some_0.mapping_4k == old_u.process_map[p].pagetable->Some_0.mapping_4k
        &&& new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
        &&& new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
        &&& (new_u.process_map[p].iommu_table is Some) == (old_u.process_map[p].iommu_table is Some)
        &&& new_u.process_map[p].iommu_table->Some_0.mapping_4k == old_u.process_map[p].iommu_table->Some_0.mapping_4k
        &&& new_u.process_map[p].iommu_table->Some_0.mapping_2m == old_u.process_map[p].iommu_table->Some_0.mapping_2m
        &&& new_u.process_map[p].iommu_table->Some_0.mapping_1g == old_u.process_map[p].iommu_table->Some_0.mapping_1g
    });
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] t != peer_ptr ==> new_u.thread_map[t].state == old_u.thread_map[t].state);
    assert(!(new_u.thread_map[peer_ptr].state is IPC_TRANSIT));
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] new_u.endpoint_map[e].owning_threads == old_u.endpoint_map[e].owning_threads);
    assert(forall|e: RwLockEndpointPtr, j: int| #![trigger new_u.endpoint_map[e].queue[j]] e != ep_ptr ==> new_u.endpoint_map[e].queue[j] == old_u.endpoint_map[e].queue[j]);
    assert(forall|j: int| #![trigger new_u.endpoint_map[ep_ptr].queue[j]]
        0 <= j < new_u.endpoint_map[ep_ptr].queue.len() ==> new_u.endpoint_map[ep_ptr].queue[j] == old_u.endpoint_map[ep_ptr].queue[j + 1]);
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] e != ep_ptr ==> new_u.endpoint_map[e].queue.len() == old_u.endpoint_map[e].queue.len());
    assert(new_u.endpoint_map[ep_ptr].queue.len() + 1 == old_u.endpoint_map[ep_ptr].queue.len());
    assert(domains_disjoint(new_u, a, b));
    assert(domain_no_iommu_huge(new_u, a) && domain_no_iommu_huge(new_u, b));
    assert(endpoint_iso(new_u, a, b));
    assert(inflight_iso(new_u, a, b) && inflight_iso(new_u, b, a));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A call handoff from a running thread of `a` touches only its cpu, itself, the endpoint it holds, and the
/// receive-call head, which is of its container, so it leaves the view of `b` unchanged.
pub proof fn ipc_call_handoff_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, in_interrupt: bool, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_call_handoff_step_pre(old_u, cpu_id, ep_idx),
        ipc_call_handoff_step(old_u, new_u, cpu_id, ep_idx, in_interrupt, flushed_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step);
    reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf);
}

/// Equal views of `b` and the same call handoff, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_call_handoff_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, in_interrupt: bool, flushed_pcid: Option<Pcid>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_call_handoff_step_pre(u1, cpu_id, ep_idx), ipc_call_handoff_step(u1, n1, cpu_id, ep_idx, in_interrupt, flushed_pcid),
        ipc_call_handoff_step_pre(u2, cpu_id, ep_idx), ipc_call_handoff_step(u2, n2, cpu_id, ep_idx, in_interrupt, flushed_pcid),
        step_choice(StepLabel::IpcCallHandoff { channel_index: ep_idx, in_interrupt, flushed_pcid }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcCallHandoff { channel_index: ep_idx, in_interrupt, flushed_pcid }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcCallHandoff { channel_index: ep_idx, in_interrupt, flushed_pcid }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step);
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let caller_ptr = cpu.current_thread->Some_0;
        let caller = v.threads[caller_ptr];
        let ep_ptr = caller.endpoint_descriptors[ep_idx as int]->Some_0;
        let endpoint = v.held_endpoints[caller_ptr][ep_idx as int]->Some_0;
        let callee_ptr = endpoint.queue[0];
        let callee = v.threads[callee_ptr];
        let new_ep = EndpointU { queue: endpoint.queue.skip(1), ..endpoint };
        DomainView {
            threads: v.threads.insert(caller_ptr, ThreadU { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), ..caller })
                .insert(callee_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), last_cpu: cpu_id, blocking_endpoint_ptr: None, ..callee }),
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { current_process: Some(callee.owning_proc), current_thread: Some(callee_ptr), ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_call_handoff_step_lr` preserves isolation.
pub proof fn ipc_call_handoff_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, in_interrupt: bool, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_call_handoff_step_pre(old_u, cpu_id, ep_idx),
        ipc_call_handoff_step(old_u, new_u, cpu_id, ep_idx, in_interrupt, flushed_pcid),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step);
    reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_u_endpoint_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Accepting a call on a running thread of `a` touches only itself, the endpoint it holds, and the calling
/// head, which is of its container, so it leaves the view of `b` unchanged.
pub proof fn ipc_accept_call_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_accept_call_step_pre(old_u, cpu_id, ep_idx),
        ipc_accept_call_step(old_u, new_u, cpu_id, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(kernel_u_ipc_accept_call_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf);
}

/// Equal views of `b` and the same call acceptance, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_accept_call_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_accept_call_step_pre(u1, cpu_id, ep_idx), ipc_accept_call_step(u1, n1, cpu_id, ep_idx),
        ipc_accept_call_step_pre(u2, cpu_id, ep_idx), ipc_accept_call_step(u2, n2, cpu_id, ep_idx),
        step_choice(StepLabel::IpcAcceptCall { channel_index: ep_idx }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcAcceptCall { channel_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcAcceptCall { channel_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    let post = |v: DomainView| {
        let callee_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let callee = v.threads[callee_ptr];
        let ep_ptr = callee.endpoint_descriptors[ep_idx as int]->Some_0;
        let endpoint = v.held_endpoints[callee_ptr][ep_idx as int]->Some_0;
        let caller_ptr = endpoint.queue[0];
        let caller = v.threads[caller_ptr];
        let new_ep = EndpointU { queue: endpoint.queue.skip(1), ..endpoint };
        DomainView {
            threads: v.threads.insert(callee_ptr, ThreadU { caller: Some(caller_ptr), ..callee }).insert(caller_ptr, ThreadU {
                state: ThreadState::WAITING_REPLY { in_interrupt: caller.state->CALLING_in_interrupt }, callee: Some(callee_ptr), blocking_endpoint_ptr: None, ..caller
            }),
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_ipc_accept_call_changed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_ipc_accept_call_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_accept_call_step_lr` preserves isolation.
pub proof fn ipc_accept_call_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_accept_call_step_pre(old_u, cpu_id, ep_idx),
        ipc_accept_call_step(old_u, new_u, cpu_id, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(kernel_u_ipc_accept_call_changed); reveal(kernel_u_endpoint_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A reply handoff from a running thread of `a` touches only its cpu, itself, the endpoint it holds, and its
/// recorded caller, which is of its container, so it leaves the view of `b` unchanged.
pub proof fn ipc_reply_handoff_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_handoff_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_handoff_step(old_u, new_u, cpu_id, ep_idx, flushed_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    reveal(kernel_u_ipc_reply_handoff_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf);
}

/// Equal views of `b` and the same reply handoff, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_reply_handoff_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, flushed_pcid: Option<Pcid>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_handoff_step_pre(u1, cpu_id, ep_idx), ipc_reply_handoff_step(u1, n1, cpu_id, ep_idx, flushed_pcid),
        ipc_reply_handoff_step_pre(u2, cpu_id, ep_idx), ipc_reply_handoff_step(u2, n2, cpu_id, ep_idx, flushed_pcid),
        step_choice(StepLabel::IpcReplyHandoff { channel_index: ep_idx, flushed_pcid }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyHandoff { channel_index: ep_idx, flushed_pcid }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyHandoff { channel_index: ep_idx, flushed_pcid }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let callee_ptr = cpu.current_thread->Some_0;
        let callee = v.threads[callee_ptr];
        let ep_ptr = callee.endpoint_descriptors[ep_idx as int]->Some_0;
        let endpoint = v.held_endpoints[callee_ptr][ep_idx as int]->Some_0;
        let caller_ptr = callee.caller->Some_0;
        let caller = v.threads[caller_ptr];
        let new_ep = EndpointU { queue: endpoint.queue.push(callee_ptr), queue_state: if endpoint.queue.len() == 0 { EndpointState::RECEIVE } else { endpoint.queue_state }, ..endpoint };
        DomainView {
            threads: v.threads.insert(callee_ptr, ThreadU { state: ThreadState::RECEIVING_CALL, caller: None, blocking_endpoint_ptr: Some(ep_ptr), ipc_payload: IpcPayload::Empty, ..callee })
                .insert(caller_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, ..caller }),
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { current_process: Some(caller.owning_proc), current_thread: Some(caller_ptr), ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_ipc_reply_handoff_changed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_ipc_reply_handoff_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_reply_handoff_step_lr` preserves isolation.
pub proof fn ipc_reply_handoff_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_handoff_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_handoff_step(old_u, new_u, cpu_id, ep_idx, flushed_pcid),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    reveal(kernel_u_ipc_reply_handoff_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Taking over the dangling thread of the killed caller of a running thread of `a` touches only its cpu, itself, and that
/// dangling thread, which shares its container, so it leaves the view of `b` unchanged.
pub proof fn ipc_reply_dangling_caller_taken_over_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_and_receive_take_over_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_dangling_caller_take_over_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// Equal views of `b` and the same takeover of the dangling thread of a killed caller, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_reply_dangling_caller_taken_over_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_and_receive_take_over_step_pre(u1, cpu_id, ep_idx), ipc_reply_dangling_caller_take_over_step(u1, n1, cpu_id),
        ipc_reply_and_receive_take_over_step_pre(u2, cpu_id, ep_idx), ipc_reply_dangling_caller_take_over_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcReplyDanglingCallerTakenOver { channel_index: ep_idx }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyDanglingCallerTakenOver { channel_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyDanglingCallerTakenOver { channel_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let callee_ptr = cpu.current_thread->Some_0;
        let dangling_ptr = v.threads[callee_ptr].caller->Some_0;
        DomainView {
            threads: v.threads.insert(callee_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, caller: None, syscall_progress: Some(SyscallProgress::ReplyDangling { caller: dangling_ptr }), ..v.threads[callee_ptr]
            }).insert(dangling_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[dangling_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
}

/// The step of `ipc_reply_dangling_caller_taken_over_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_and_receive_take_over_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_dangling_caller_take_over_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A reply that wakes the caller of a running thread of `a` touches only that thread, its caller, which shares its container,
/// and the scheduler of that container, so it leaves the view of `b` unchanged.
pub proof fn ipc_reply_wake_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, payload: IpcPayload, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_step_pre(old_u, cpu_id),
        ipc_reply_wake_step(old_u, new_u, cpu_id, payload),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same waking reply, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_reply_wake_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, payload: IpcPayload, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_wake_step_pre(u1, cpu_id), ipc_reply_wake_step(u1, n1, cpu_id, payload),
        ipc_reply_wake_step_pre(u2, cpu_id), ipc_reply_wake_step(u2, n2, cpu_id, payload),
        step_choice(StepLabel::IpcReplyWake { payload }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyWake { payload }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyWake { payload }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let callee_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let callee = v.threads[callee_ptr];
        let caller_ptr = callee.caller->Some_0;
        let caller = v.threads[caller_ptr];
        let c = v.containers[caller.owning_container];
        DomainView {
            containers: v.containers.insert(caller.owning_container, ContainerU { scheduler: c.scheduler.update(cpu_id as int, c.scheduler[cpu_id as int].push(caller_ptr)), ..c }),
            threads: v.threads.insert(callee_ptr, ThreadU { caller: None, ..callee }).insert(caller_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(ipc_reply_result(caller.state, payload)), ..caller
            }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_reply_wake_step_lr` preserves isolation.
pub proof fn ipc_reply_wake_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, payload: IpcPayload, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_step_pre(old_u, cpu_id),
        ipc_reply_wake_step(old_u, new_u, cpu_id, payload),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A reply of a running thread of `a` that takes over the dangling thread of its killed caller, which shares its container,
/// touches only its cpu, itself, and that dangling thread, so it leaves the view of `b` unchanged.
pub proof fn ipc_reply_wake_dangling_caller_taken_over_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_take_over_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_take_over_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// Equal views of `b` and the same takeover of the dangling thread of a killed caller by a waking reply, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_reply_wake_dangling_caller_taken_over_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_wake_take_over_step_pre(u1, cpu_id), ipc_reply_dangling_caller_take_over_step(u1, n1, cpu_id),
        ipc_reply_wake_take_over_step_pre(u2, cpu_id), ipc_reply_dangling_caller_take_over_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcReplyWakeDanglingCallerTakenOver, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyWakeDanglingCallerTakenOver, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyWakeDanglingCallerTakenOver, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let callee_ptr = cpu.current_thread->Some_0;
        let dangling_ptr = v.threads[callee_ptr].caller->Some_0;
        DomainView {
            threads: v.threads.insert(callee_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, caller: None, syscall_progress: Some(SyscallProgress::ReplyDangling { caller: dangling_ptr }), ..v.threads[callee_ptr]
            }).insert(dangling_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[dangling_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_take_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
}

/// The step of `ipc_reply_wake_dangling_caller_taken_over_step_lr` preserves isolation.
pub proof fn ipc_reply_wake_dangling_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_take_over_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_take_over_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_take_over_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Releasing the cpu and the running thread of `a` after a reply to a dangling thread touches only those two, so it leaves
/// the view of `b` unchanged.
pub proof fn ipc_reply_dangling_caller_released_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_release_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same release after a reply to a dangling thread, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_reply_dangling_caller_released_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_dangling_caller_release_step_pre(u1, cpu_id), ipc_reply_dangling_caller_release_step(u1, n1, cpu_id),
        ipc_reply_dangling_caller_release_step_pre(u2, cpu_id), ipc_reply_dangling_caller_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcReplyDanglingCallerReleased, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyDanglingCallerReleased, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyDanglingCallerReleased, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let callee_ptr = cpu.current_thread->Some_0;
        DomainView {
            threads: v.threads.insert(callee_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..v.threads[callee_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_reply_dangling_caller_released_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_released_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_release_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A reclaim step of a reply to the dangling thread of a killed caller, on a cpu of `a`, changes or removes only threads of the
/// running thread's container, in `a`, an endpoint that `b` neither owns nor holds, and that container's scheduler, so it
/// leaves the view of `b` unchanged.
pub proof fn ipc_reply_dangling_reclaimed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_release_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(ipc_reply_dangling_caller_release_step_pre); reveal(kernel_u_cpu_ownership_wf);
    if kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_caller_woken);
        let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_dangling_caller_taken_over);
        let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id) {
        reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_object_page_owner_wf);
        let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
    } else {
        reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    }
}

/// The least member of `s` from `from` below `bound`; `bound` or above when there is none.
pub open spec fn ipc_least_int_from(s: Set<int>, from: int, bound: int) -> int
    decreases bound - from,
{ if from >= bound || s.contains(from) { from } else { ipc_least_int_from(s, from + 1, bound) } }

/// The least member of `s` from `from`; above `usize::MAX` when there is none.
pub open spec fn ipc_least_usize_from(s: Set<usize>, from: int) -> int
    decreases usize::MAX + 1 - from,
{ if from > usize::MAX || (from >= 0 && s.contains(from as usize)) { from } else { ipc_least_usize_from(s, from + 1) } }

/// The least element of `s`.
pub open spec fn ipc_least_usize(s: Set<usize>) -> usize { ipc_least_usize_from(s, 0) as usize }

/// A member `x` of `s` from `from` below `bound` makes the least member of `s` from `from` a member of `s`.
pub proof fn ipc_member_implies_least_int_from_member(s: Set<int>, from: int, bound: int, x: int)
    requires s.contains(x), from <= x < bound,
    ensures s.contains(ipc_least_int_from(s, from, bound)), from <= ipc_least_int_from(s, from, bound) <= x,
    decreases x - from,
{ if !s.contains(from) { ipc_member_implies_least_int_from_member(s, from + 1, bound, x); } }

/// A nonempty `s` of integers in `[0, bound)` holds its least member.
pub proof fn ipc_nonempty_implies_least_int_from_member(s: Set<int>, bound: int)
    requires s.len() != 0, forall|x: int| #![trigger s.contains(x)] s.contains(x) ==> 0 <= x < bound,
    ensures s.contains(ipc_least_int_from(s, 0, bound)), 0 <= ipc_least_int_from(s, 0, bound),
{
    assert forall|x: int| #![trigger s.contains(x)] s.contains(x) implies s.contains(ipc_least_int_from(s, 0, bound)) && 0 <= ipc_least_int_from(s, 0, bound) by {
        ipc_member_implies_least_int_from_member(s, 0, bound, x);
    };
    if !s.contains(ipc_least_int_from(s, 0, bound)) { assert(s =~= Set::<int>::empty()); }
}

/// A member `x` of `s` at or above `from` makes the least member of `s` from `from` a member of `s`.
pub proof fn ipc_member_implies_least_usize_from_member(s: Set<usize>, from: int, x: usize)
    requires s.contains(x), 0 <= from <= x,
    ensures 0 <= ipc_least_usize_from(s, from) <= x, s.contains(ipc_least_usize_from(s, from) as usize),
    decreases x - from,
{ if !s.contains(from as usize) { ipc_member_implies_least_usize_from_member(s, from + 1, x); } }

/// A nonempty `s` holds its least element.
pub proof fn ipc_nonempty_implies_least_usize_member(s: Set<usize>)
    requires s.len() != 0,
    ensures s.contains(ipc_least_usize(s)),
{
    assert forall|x: usize| #![trigger s.contains(x)] s.contains(x) implies s.contains(ipc_least_usize(s)) by { ipc_member_implies_least_usize_from_member(s, 0, x); };
    if !s.contains(ipc_least_usize(s)) { assert(s =~= Set::<usize>::empty()); }
}

/// The choice of a reclaim step of a reply to the dangling thread of a killed caller, from `old_u` to `new_u`: the killed thread
/// whose caller it wakes (`-1`) or takes over (`-2`), the dangling thread it reclaims (`-3`), or the least thread it changes and
/// the least descriptor of that thread it releases.
pub open spec fn ipc_reply_dangling_reclaimed_choice(old_u: KernelU, new_u: KernelU) -> StepChoice {
    let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
    let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
    let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    let thrd_ptr = ipc_least_usize(changed);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[thrd_ptr].endpoint_descriptors[j] != old_u.thread_map[thrd_ptr].endpoint_descriptors[j]);
    if woken.len() != 0 { StepChoice::Reclaim(old_u.thread_map[ipc_least_usize(woken)].callee->Some_0, -1) }
    else if taken.len() != 0 { StepChoice::Reclaim(old_u.thread_map[ipc_least_usize(taken)].callee->Some_0, -2) }
    else if removed.len() != 0 { StepChoice::Reclaim(ipc_least_usize(removed), -3) }
    else { StepChoice::Reclaim(thrd_ptr, ipc_least_int_from(dropped, 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int)) }
}

/// The view of `b` after a reclaim step of a reply to a dangling thread, taken by a cpu of `b`, from its view `v` before and the
/// choice `choice` (`ipc_reply_dangling_reclaimed_choice`). A released endpoint may lie outside `b`; the view holds it wherever a
/// thread of `b` holds it, and a last reference is held by no other descriptor.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_reclaimed_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = choice->Reclaim_0;
    let index = choice->Reclaim_1;
    let thread = v.threads[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let caller = v.threads[caller_ptr];
    let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
    let endpoint = v.held_endpoints[thrd_ptr][index]->Some_0;
    let released = v.threads.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread });
    if index == -1 {
        let container = v.containers[caller.owning_container];
        DomainView {
            containers: v.containers.insert(caller.owning_container, ContainerU {
                scheduler: container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(caller_ptr)), ..container
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
            }),
            ..v
        }
    } else if index == -2 {
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
                state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller
            }),
            ..v
        }
    } else if index == -3 {
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_threads: if c == thread.owning_container { v.containers[c].owned_threads.remove(thrd_ptr) } else { v.containers[c].owned_threads },
                quota_4k: if v.containers[c].owned_pages.contains(thrd_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: v.threads.remove(thrd_ptr), held_endpoints: v.held_endpoints.remove(thrd_ptr), ..v
        }
    } else if endpoint.owning_threads.len() > 1 {
        DomainView {
            threads: released,
            endpoints: if v.endpoints.dom().contains(ep_ptr) {
                v.endpoints.insert(ep_ptr, EndpointU { owning_threads: v.endpoints[ep_ptr].owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..v.endpoints[ep_ptr] })
            } else { v.endpoints },
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
                if t == thrd_ptr && i == index { None } else if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) {
                    Some(EndpointU { owning_threads: v.held_endpoints[t][i]->Some_0.owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..v.held_endpoints[t][i]->Some_0 })
                } else { v.held_endpoints[t][i] })),
            ..v
        }
    } else {
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_endpoints: if c == endpoint.owning_container { v.containers[c].owned_endpoints.remove(ep_ptr) } else { v.containers[c].owned_endpoints },
                quota_4k: if v.containers[c].owned_pages.contains(ep_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: released, endpoints: v.endpoints.remove(ep_ptr), held_endpoints: v.held_endpoints.insert(thrd_ptr, v.held_endpoints[thrd_ptr].update(index, None)),
            ..v
        }
    }
}

/// The container of the running thread of a reply to a dangling thread on a cpu of `b` lies in `b`.
pub proof fn ipc_reply_dangling_caller_held_step_pre_implies_running_container_in_domain(u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), steps_in_domain(u, cpu_id, b), ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
    ensures
        u.container_map.dom().contains(u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        in_domain(u, b, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
{ reveal(ipc_reply_dangling_caller_release_step_pre); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a reclaim step that wakes the caller of a killed thread is `ipc_reply_dangling_reclaimed_post_view` of its
/// view before.
pub proof fn ipc_reply_dangling_reclaimed_caller_woken_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
        killed_thread_reclaim_within_container(u, n, cpu_id, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_killed_thread_caller_woken(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, ipc_reply_dangling_reclaimed_choice(u, n)),
{
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && n.thread_map[t].state is SCHEDULED);
    ipc_reply_dangling_caller_held_step_pre_implies_running_container_in_domain(u, cpu_id, b);
    assert(woken.len() == 1) by { reveal(kernel_u_killed_thread_caller_woken); };
    ipc_nonempty_implies_least_usize_member(woken);
    let caller_ptr = ipc_least_usize(woken);
    let caller = u.thread_map[caller_ptr];
    let thrd_ptr = caller.callee->Some_0;
    let thread = u.thread_map[thrd_ptr];
    let container = u.container_map[caller.owning_container];
    assert(u.thread_map.dom().contains(thrd_ptr) && thread.caller == Some(caller_ptr) && thread.state is KILLED && n == (KernelU {
        container_map: u.container_map.insert(caller.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(caller_ptr)), ..container
        }),
        thread_map: u.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..u
    })) by { reveal(kernel_u_killed_thread_caller_woken); };
    assert(domain_view(n, b) =~~= ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, StepChoice::Reclaim(thrd_ptr, -1))) by {
        reveal(ipc_reply_dangling_reclaimed_post_view);
    };
}

/// The view of `b` after a reclaim step that takes over the dangling caller of a killed thread is
/// `ipc_reply_dangling_reclaimed_post_view` of its view before.
pub proof fn ipc_reply_dangling_reclaimed_caller_taken_over_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
        killed_thread_reclaim_within_container(u, n, cpu_id, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_killed_thread_dangling_caller_taken_over(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, ipc_reply_dangling_reclaimed_choice(u, n)),
{
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && n.thread_map[t].state is SCHEDULED);
    let taken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is DANGLING && n.thread_map[t].state is KILLED);
    ipc_reply_dangling_caller_held_step_pre_implies_running_container_in_domain(u, cpu_id, b);
    assert(taken.len() == 1) by { reveal(kernel_u_killed_thread_dangling_caller_taken_over); };
    ipc_nonempty_implies_least_usize_member(taken);
    let caller_ptr = ipc_least_usize(taken);
    let caller = u.thread_map[caller_ptr];
    let thrd_ptr = caller.callee->Some_0;
    let thread = u.thread_map[thrd_ptr];
    assert(u.thread_map.dom().contains(thrd_ptr) && thread.caller == Some(caller_ptr) && thread.state is KILLED && n == (KernelU {
        thread_map: u.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller
        }),
        ..u
    })) by { reveal(kernel_u_killed_thread_dangling_caller_taken_over); };
    assert(woken =~= Set::<RwLockThreadPtr>::empty());
    assert(domain_view(n, b) =~~= ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, StepChoice::Reclaim(thrd_ptr, -2))) by {
        reveal(ipc_reply_dangling_reclaimed_post_view);
    };
}

/// The view of `b` after a reclaim step that reclaims a killed dangling thread is `ipc_reply_dangling_reclaimed_post_view` of its
/// view before.
pub proof fn ipc_reply_dangling_reclaimed_thread_reclaimed_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
        killed_thread_reclaim_within_container(u, n, cpu_id, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_dangling_thread_reclaimed(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, ipc_reply_dangling_reclaimed_choice(u, n)),
{
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && n.thread_map[t].state is SCHEDULED);
    let taken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is DANGLING && n.thread_map[t].state is KILLED);
    let removed = u.thread_map.dom().difference(n.thread_map.dom());
    ipc_reply_dangling_caller_held_step_pre_implies_running_container_in_domain(u, cpu_id, b);
    assert(removed.len() == 1) by { reveal(kernel_u_dangling_thread_reclaimed); };
    ipc_nonempty_implies_least_usize_member(removed);
    let dangling_ptr = ipc_least_usize(removed);
    let dangling = u.thread_map[dangling_ptr];
    assert(dangling.state is KILLED && n == (KernelU {
        container_map: Map::new(u.container_map.dom(), |c: RwLockContainerPtr| {
            let container = u.container_map[c];
            ContainerU {
                owned_threads: if c == dangling.owning_container { container.owned_threads.remove(dangling_ptr) } else { container.owned_threads },
                quota_4k: if container.owned_pages.contains(dangling_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
            }
        }),
        thread_map: u.thread_map.remove(dangling_ptr),
        ..u
    })) by { reveal(kernel_u_dangling_thread_reclaimed); };
    assert(woken =~= Set::<RwLockThreadPtr>::empty());
    assert(taken =~= Set::<RwLockThreadPtr>::empty());
    assert(domain_view(n, b) =~~= ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, StepChoice::Reclaim(dangling_ptr, -3))) by {
        reveal(ipc_reply_dangling_reclaimed_post_view);
    };
}

/// The view of `b` after a reclaim step that releases a descriptor of a killed thread, dropping a shared reference or the last
/// reference of its endpoint, is `ipc_reply_dangling_reclaimed_post_view` of its view before.
pub proof fn ipc_reply_dangling_reclaimed_descriptor_released_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
        killed_thread_reclaim_within_container(u, n, cpu_id, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id) || kernel_u_killed_thread_last_descriptor_released(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, ipc_reply_dangling_reclaimed_choice(u, n)),
{
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && n.thread_map[t].state is SCHEDULED);
    let taken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is DANGLING && n.thread_map[t].state is KILLED);
    let removed = u.thread_map.dom().difference(n.thread_map.dom());
    let changed = u.thread_map.dom().filter(|t: RwLockThreadPtr| n.thread_map[t] != u.thread_map[t]);
    ipc_reply_dangling_caller_held_step_pre_implies_running_container_in_domain(u, cpu_id, b);
    assert(changed.len() == 1) by { reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released); };
    ipc_nonempty_implies_least_usize_member(changed);
    let thrd_ptr = ipc_least_usize(changed);
    let thread = u.thread_map[thrd_ptr];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n.thread_map[thrd_ptr].endpoint_descriptors[j] != u.thread_map[thrd_ptr].endpoint_descriptors[j]);
    assert(dropped.len() == 1) by { reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released); };
    ipc_nonempty_implies_least_int_from_member(dropped, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    let index = ipc_least_int_from(dropped, 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    if index >= thread.endpoint_descriptors.len() { assert(thread.endpoint_descriptors.update(index, None) =~= thread.endpoint_descriptors); }
    let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
    let endpoint = u.endpoint_map[ep_ptr];
    assert(n.thread_map == u.thread_map.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread })
        && thread.endpoint_descriptors[index] is Some && u.endpoint_map.dom().contains(ep_ptr)) by {
        reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    };
    assert(woken =~= Set::<RwLockThreadPtr>::empty());
    assert(taken =~= Set::<RwLockThreadPtr>::empty());
    assert(removed =~= Set::<RwLockThreadPtr>::empty());
    reveal(kernel_u_endpoint_ownership_wf);
    if kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id) {
        assert(endpoint.owning_threads.len() > 1 && n == (KernelU {
            thread_map: n.thread_map,
            endpoint_map: u.endpoint_map.insert(ep_ptr, EndpointU { owning_threads: endpoint.owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..endpoint }),
            ..u
        })) by { reveal(kernel_u_killed_thread_descriptor_dropped); };
        assert(domain_view(n, b) =~~= ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, StepChoice::Reclaim(thrd_ptr, index))) by {
            reveal(ipc_reply_dangling_reclaimed_post_view);
        };
    } else {
        assert(endpoint.owning_threads == set![(thrd_ptr, index as EndpointIdx)] && n.endpoint_map == u.endpoint_map.remove(ep_ptr)
            && n.container_map == Map::new(u.container_map.dom(), |c: RwLockContainerPtr| {
                let container = u.container_map[c];
                ContainerU {
                    owned_endpoints: if c == endpoint.owning_container { container.owned_endpoints.remove(ep_ptr) } else { container.owned_endpoints },
                    quota_4k: if container.owned_pages.contains(ep_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
                }
            })
            && n == (KernelU { container_map: n.container_map, thread_map: n.thread_map, endpoint_map: n.endpoint_map, ..u })) by {
            reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
        };
        assert forall|t2: RwLockThreadPtr, i: int| #![trigger u.thread_map[t2].endpoint_descriptors[i]]
            u.thread_map.dom().contains(t2) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && u.thread_map[t2].endpoint_descriptors[i] == Some(ep_ptr)
            implies t2 == thrd_ptr && i == index by { assert(endpoint.owning_threads.contains((t2, i as EndpointIdx))); };
        assert(domain_view(n, b) =~~= ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, StepChoice::Reclaim(thrd_ptr, index))) by {
            reveal(ipc_reply_dangling_reclaimed_post_view);
        };
    }
}

/// The view of `b` after a reclaim step of a reply to a dangling thread, taken by a cpu of `b`, is
/// `ipc_reply_dangling_reclaimed_post_view` of its view before.
pub proof fn ipc_reply_dangling_reclaimed_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_reply_dangling_caller_release_step_pre(u, cpu_id),
        killed_thread_reclaim_within_container(u, n, cpu_id, u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
    ensures domain_view(n, b) == ipc_reply_dangling_reclaimed_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::IpcReplyDanglingReclaimed, u, n, cpu_id, b)),
{
    if kernel_u_killed_thread_caller_woken(u, n, cpu_id) {
        ipc_reply_dangling_reclaimed_caller_woken_implies_domain_view_is_post_view(u, n, cpu_id, b);
    } else if kernel_u_killed_thread_dangling_caller_taken_over(u, n, cpu_id) {
        ipc_reply_dangling_reclaimed_caller_taken_over_implies_domain_view_is_post_view(u, n, cpu_id, b);
    } else if kernel_u_dangling_thread_reclaimed(u, n, cpu_id) {
        ipc_reply_dangling_reclaimed_thread_reclaimed_implies_domain_view_is_post_view(u, n, cpu_id, b);
    } else {
        ipc_reply_dangling_reclaimed_descriptor_released_implies_domain_view_is_post_view(u, n, cpu_id, b);
    }
}

/// Equal views of `b` and the same reclaim step of a reply to a dangling thread, taken by a cpu of `b` in both states with the
/// same choice of reclaimed thread and descriptor, give equal views of `b` afterwards.
pub proof fn ipc_reply_dangling_reclaimed_steps_from_equal_views_and_reclaim_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_reply_dangling_caller_release_step_pre(u1, cpu_id),
        killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        ipc_reply_dangling_caller_release_step_pre(u2, cpu_id),
        killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.thread_map[u2.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        step_choice(StepLabel::IpcReplyDanglingReclaimed, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcReplyDanglingReclaimed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcReplyDanglingReclaimed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    ipc_reply_dangling_reclaimed_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    ipc_reply_dangling_reclaimed_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `ipc_reply_dangling_reclaimed_step_lr` preserves isolation. A reclaimed dangling thread holds no endpoint in the
/// well-formed state after the step, and a released endpoint has no waiting thread.
pub proof fn ipc_reply_dangling_reclaimed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_release_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_ownership_wf(new_u),
    ensures isolated(new_u, a, b),
{
    if kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_descriptor_dropped);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies memory_iso(new_u, a, b) by {
                process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
                memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
            };
            if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_caller_woken);
        let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
        assert forall|t: RwLockThreadPtr| #![trigger woken.contains(t)] woken.contains(t) implies isolated(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_thread_dangling_caller_taken_over);
        let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
        assert forall|t: RwLockThreadPtr| #![trigger taken.contains(t)] taken.contains(t) implies isolated(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id) {
        reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_endpoint_ownership_wf);
        let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
        assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
    } else {
        reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies memory_iso(new_u, a, b) by {
                process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
                memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
            };
            if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    }
}

/// Moving the queue head of an endpoint a running thread of `a` holds into transit with that thread as its partner locks
/// only objects of `a` and that head, which is outside `b`.
pub proof fn ipc_endpoint_transit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload_index: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_endpoint_transit_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload_index),
        ipc_endpoint_transit_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload_index),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_endpoint_transit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same endpoint transit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_endpoint_transit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState,
    payload_index: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_endpoint_transit_step_pre(u1, cpu_id, ep_idx, waiting_state, payload_index), ipc_endpoint_transit_step(u1, n1, cpu_id, ep_idx, waiting_state, payload_index),
        ipc_endpoint_transit_step_pre(u2, cpu_id, ep_idx, waiting_state, payload_index), ipc_endpoint_transit_step(u2, n2, cpu_id, ep_idx, waiting_state, payload_index),
        step_choice(StepLabel::IpcEndpointTransit { channel_index: ep_idx, waiting_state, payload_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcEndpointTransit { channel_index: ep_idx, waiting_state, payload_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcEndpointTransit { channel_index: ep_idx, waiting_state, payload_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thread->Some_0;
        let thread = v.threads[thrd_ptr];
        let ep_ptr = thread.endpoint_descriptors[ep_idx as int]->Some_0;
        let endpoint = v.held_endpoints[thrd_ptr][ep_idx as int]->Some_0;
        let peer_ptr = endpoint.queue[0];
        let peer = v.threads[peer_ptr];
        let new_ep = EndpointU { queue: endpoint.queue.skip(1), ..endpoint };
        let progress = SyscallProgress::IpcEndpoint { peer: peer_ptr, caller_sends: waiting_state is SENDING, payload_index };
        let threads = v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread });
        DomainView {
            threads: if v.threads.dom().contains(peer_ptr) {
                threads.insert(peer_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_endpoint_ptr: None,
                    state: ThreadState::IPC_TRANSIT { partner: thrd_ptr, wait: if peer.state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..peer })
            } else { threads },
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_endpoint_transit_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_endpoint_transit_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_endpoint_transit_step_lr` preserves isolation.
pub proof fn ipc_endpoint_transit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload_index: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_endpoint_transit_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload_index),
        ipc_endpoint_transit_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload_index),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_endpoint_transit_step);
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let channel_ptr = old_u.thread_map[thrd_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    let peer_ptr = old_u.endpoint_map[channel_ptr].queue[0];
    let container = old_u.thread_map[thrd_ptr].owning_container;
    assert(in_domain(old_u, a, container) && !in_domain(old_u, b, container)) by { reveal(kernel_u_cpu_ownership_wf); };
    assert(!in_domain(old_u, b, old_u.thread_map[peer_ptr].owning_container)) by {
        reveal(kernel_u_endpoint_ownership_wf);
        assert(old_u.endpoint_map[channel_ptr].owning_threads.contains((thrd_ptr, ep_idx)));
    };
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] t != peer_ptr ==> new_u.thread_map[t].state == old_u.thread_map[t].state);
    assert(new_u.thread_map[peer_ptr].state->IPC_TRANSIT_partner == thrd_ptr);
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] new_u.endpoint_map[e].owning_threads == old_u.endpoint_map[e].owning_threads);
    assert(forall|e: RwLockEndpointPtr, j: int| #![trigger new_u.endpoint_map[e].queue[j]] e != channel_ptr ==> new_u.endpoint_map[e].queue[j] == old_u.endpoint_map[e].queue[j]);
    assert(forall|j: int| #![trigger new_u.endpoint_map[channel_ptr].queue[j]]
        0 <= j < new_u.endpoint_map[channel_ptr].queue.len() ==> new_u.endpoint_map[channel_ptr].queue[j] == old_u.endpoint_map[channel_ptr].queue[j + 1]);
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]] e != channel_ptr ==> new_u.endpoint_map[e].queue.len() == old_u.endpoint_map[e].queue.len());
    assert(new_u.endpoint_map[channel_ptr].queue.len() + 1 == old_u.endpoint_map[channel_ptr].queue.len());
    assert(endpoint_iso(new_u, a, b));
    assert(inflight_iso(new_u, a, b) && inflight_iso(new_u, b, a));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Finishing an endpoint transfer on a cpu of `a` hands an endpoint between its running thread and its
/// `peer` in transit with it, which is outside `b`. `payload` is the endpoint at the peer's payload descriptor; when the
/// running thread receives from a peer outside `a`, no thread of `b` holds `payload`.
pub proof fn ipc_endpoint_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, peer: RwLockThreadPtr, payload: RwLockEndpointPtr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_endpoint_exit_step_pre(old_u, cpu_id),
        ipc_endpoint_exit_step(old_u, new_u, cpu_id),
        peer == old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_peer,
        payload == old_u.thread_map[peer].endpoint_descriptors[old_u.thread_map[peer].ipc_payload->Endpoint_endpoint_index as int]->Some_0,
        !old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_caller_sends
            && !in_domain(old_u, a, old_u.thread_map[peer].owning_container) ==> forall|t: RwLockThreadPtr, i: EndpointIdx|
            #![trigger old_u.endpoint_map[payload].owning_threads.contains((t, i))]
            old_u.endpoint_map[payload].owning_threads.contains((t, i)) ==> !in_domain(old_u, b, old_u.thread_map[t].owning_container),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after an endpoint transfer finished by a cpu of `b`, from its view `v` before the step and `inputs`
/// (`ipc_endpoint_finish_post_view_inputs`): the peer, the transfer result, and the payload endpoint.
#[verifier::opaque]
pub open spec fn ipc_endpoint_finish_post_view(v: DomainView, cpu_id: CpuId, inputs: (ThreadU, RetValueType, EndpointU)) -> DomainView {
    let (peer, result, endpoint) = inputs;
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = v.threads[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    let peer_ptr = progress->IpcEndpoint_peer;
    let sends = progress->IpcEndpoint_caller_sends;
    let peer_index = peer.ipc_payload->Endpoint_endpoint_index;
    let source_index = if sends { progress->IpcEndpoint_payload_index } else { peer_index };
    let target_index = if sends { peer_index } else { progress->IpcEndpoint_payload_index };
    let receiver_ptr = if sends { peer_ptr } else { thrd_ptr };
    let receiver = if sends { peer } else { thread };
    let payload = (if sends { thread } else { peer }).endpoint_descriptors[source_index as int]->Some_0;
    let new_ep = EndpointU { owning_threads: if result is Success { endpoint.owning_threads.insert((receiver_ptr, target_index)) } else { endpoint.owning_threads }, ..endpoint };
    let received = if result is Success && v.threads.dom().contains(receiver_ptr) {
        v.threads.insert(receiver_ptr, ThreadU { endpoint_descriptors: receiver.endpoint_descriptors.update(target_index as int, Some(payload)), ..receiver })
    } else { v.threads };
    let threads = received.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..received[thrd_ptr] });
    let wake_cpu = if peer.owning_container == thread.owning_container { cpu_id } else { peer.last_cpu };
    let pc = v.containers[peer.owning_container];
    let new_threads = if v.threads.dom().contains(peer_ptr) {
        threads.insert(peer_ptr, ThreadU { lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None,
            ipc_payload: IpcPayload::Empty, error_code: Some(result), ..threads[peer_ptr] })
    } else { threads };
    DomainView {
        containers: if v.containers.dom().contains(peer.owning_container) {
            v.containers.insert(peer.owning_container, ContainerU { scheduler: pc.scheduler.update(wake_cpu as int, pc.scheduler[wake_cpu as int].push(peer_ptr)), ..pc })
        } else { v.containers },
        threads: new_threads,
        endpoints: if v.endpoints.dom().contains(payload) { v.endpoints.insert(payload, new_ep) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
            |i: int| if new_threads[t].endpoint_descriptors[i] == Some(payload) { Some(new_ep) } else { v.held_endpoints[t][i] })),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })), ..v
    }
}

/// The objects an endpoint-transfer finish from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the peer, the
/// transfer result, and the payload endpoint.
pub open spec fn ipc_endpoint_finish_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> (ThreadU, RetValueType, EndpointU) {
    let thrd_ptr = u.cpu_array[cpu_id as int].current_thread->Some_0;
    let progress = u.thread_map[thrd_ptr].syscall_progress->Some_0;
    let peer = u.thread_map[progress->IpcEndpoint_peer];
    let sender = if progress->IpcEndpoint_caller_sends { u.thread_map[thrd_ptr] } else { peer };
    let source_index = if progress->IpcEndpoint_caller_sends { progress->IpcEndpoint_payload_index } else { peer.ipc_payload->Endpoint_endpoint_index };
    (peer, ipc_endpoint_finish_result(u, cpu_id), u.endpoint_map[sender.endpoint_descriptors[source_index as int]->Some_0])
}

/// The view of `b` after an endpoint transfer finished by a cpu of `b` is `ipc_endpoint_finish_post_view` of its view before.
pub proof fn ipc_endpoint_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_endpoint_exit_step_pre(u, cpu_id), ipc_endpoint_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_endpoint_finish_post_view(domain_view(u, b), cpu_id, ipc_endpoint_finish_post_view_inputs(u, n, cpu_id, b)),
{
    let w = domain_view(n, b);
    let p = ipc_endpoint_finish_post_view(domain_view(u, b), cpu_id, ipc_endpoint_finish_post_view_inputs(u, n, cpu_id, b));
    assert(w.containers =~= p.containers) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w.threads =~= p.threads) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w.endpoints =~= p.endpoints) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w.held_endpoints =~~= p.held_endpoints) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
        let thrd_ptr = u.cpu_array[cpu_id as int].current_thread->Some_0;
        let progress = u.thread_map[thrd_ptr].syscall_progress->Some_0;
        let peer_ptr = progress->IpcEndpoint_peer;
        let sends = progress->IpcEndpoint_caller_sends;
        let peer_index = u.thread_map[peer_ptr].ipc_payload->Endpoint_endpoint_index;
        let receiver = if sends { peer_ptr } else { thrd_ptr };
        let target_index = if sends { peer_index } else { progress->IpcEndpoint_payload_index };
        let payload = u.thread_map[if sends { thrd_ptr } else { peer_ptr }].endpoint_descriptors[(if sends { progress->IpcEndpoint_payload_index } else { peer_index }) as int]->Some_0;
        let success = ipc_endpoint_finish_result(u, cpu_id) is Success;
        let rd = u.thread_map[receiver].endpoint_descriptors;
        assert(!(0 <= target_index < rd.len()) ==> rd.update(target_index as int, Some(payload)) =~= rd);
    };
    assert(w.cpus =~= p.cpus) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w.processes =~= p.processes && w.pci_attached =~~= p.pci_attached && w.kernel_l4_end == p.kernel_l4_end && w.pci_bars == p.pci_bars) by {
        reveal(ipc_endpoint_finish_post_view); reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w =~~= p);
}

/// Equal views of `b` and an endpoint transfer finished by a cpu of `b` in both states with the same peer and, as the payload's
/// sender or for the result, the same peer container or payload endpoint, give equal views of `b` afterwards.
pub proof fn ipc_endpoint_finish_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_endpoint_exit_step_pre(u1, cpu_id), ipc_endpoint_exit_step(u1, n1, cpu_id),
        ipc_endpoint_exit_step_pre(u2, cpu_id), ipc_endpoint_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcEndpointFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcEndpointFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcEndpointFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    let progress = u1.thread_map[caller_ptr].syscall_progress->Some_0;
    let i1 = ipc_endpoint_finish_post_view_inputs(u1, n1, cpu_id, b);
    let i2 = ipc_endpoint_finish_post_view_inputs(u2, n2, cpu_id, b);
    assert(domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr]
        && domain_view(u2, b).held_endpoints[caller_ptr][progress->IpcEndpoint_payload_index as int]
            == domain_view(u1, b).held_endpoints[caller_ptr][progress->IpcEndpoint_payload_index as int]) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_exit_step_pre);
    };
    assert(i1 == i2) by {
        ipc_endpoint_finish_result_oc(u1, u2, cpu_id, b);
        reveal(ipc_endpoint_exit_step_pre); reveal(kernel_u_cpu_ownership_wf);
    };
    ipc_endpoint_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    ipc_endpoint_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `ipc_endpoint_finish_step_lr` preserves isolation. When the running thread receives from a peer outside
/// `a`, no thread of `b` holds or waits on `payload`.
pub proof fn ipc_endpoint_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, peer: RwLockThreadPtr, payload: RwLockEndpointPtr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_endpoint_exit_step_pre(old_u, cpu_id),
        ipc_endpoint_exit_step(old_u, new_u, cpu_id),
        peer == old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_peer,
        payload == old_u.thread_map[peer].endpoint_descriptors[old_u.thread_map[peer].ipc_payload->Endpoint_endpoint_index as int]->Some_0,
        !old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_caller_sends
            && !in_domain(old_u, a, old_u.thread_map[peer].owning_container) ==> {
            &&& forall|t: RwLockThreadPtr, i: EndpointIdx| #![trigger old_u.endpoint_map[payload].owning_threads.contains((t, i))]
                old_u.endpoint_map[payload].owning_threads.contains((t, i)) ==> !in_domain(old_u, b, old_u.thread_map[t].owning_container)
            &&& forall|j: int| #![trigger old_u.endpoint_map[payload].queue[j]]
                0 <= j < old_u.endpoint_map[payload].queue.len() ==> !in_domain(old_u, b, old_u.thread_map[old_u.endpoint_map[payload].queue[j]].owning_container)
        },
    ensures
        domains_disjoint(new_u, a, b),
        domain_no_iommu_huge(new_u, a),
        domain_no_iommu_huge(new_u, b),
        memory_iso(new_u, a, b),
        endpoint_iso(new_u, a, b),
        inflight_iso(new_u, a, b),
        inflight_iso(new_u, b, a),
{
    assert(forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.endpoint_map[e].owning_threads.contains((t, i))]
        new_u.endpoint_map[e].owning_threads.contains((t, i)) ==> old_u.endpoint_map[e].owning_threads.contains((t, i))
            || t == (if old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_caller_sends {
                old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_peer
            } else { old_u.cpu_array[cpu_id as int].current_thread->Some_0 })) by { reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); };
    reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Entering a pages rendezvous on a cpu of `a` locks only objects of `a`, the queue head of a channel its running thread
/// holds, which is outside `b`, and that channel, and moves the head into transit with the running thread as its partner.
pub proof fn ipc_pages_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_enter_step_pre(old_u, cpu_id, ep_idx, waiting_state, range),
        ipc_pages_enter_step(old_u, new_u, cpu_id, ep_idx, waiting_state, range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_pages_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The view of `b` after a pages rendezvous entered by a cpu of `b`, from its view `v` before the step and the queue head `peer`
/// (`ipc_pages_enter_post_view_inputs`), whose payload range the caller records.
#[verifier::opaque]
pub open spec fn ipc_pages_enter_post_view(v: DomainView, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, peer: ThreadU) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let caller_ptr = cpu.current_thread->Some_0;
    let caller = v.threads[caller_ptr];
    let ep_ptr = caller.endpoint_descriptors[ep_idx as int]->Some_0;
    let endpoint = v.held_endpoints[caller_ptr][ep_idx as int]->Some_0;
    let peer_ptr = endpoint.queue[0];
    let peer_range = peer.ipc_payload->Pages_va_range;
    let sends = waiting_state is SENDING;
    let progress = SyscallProgress::IpcPages {
        source_range: if sends { range } else { peer_range }, target_range: if sends { peer_range } else { range }, peer: peer_ptr, tables: IpcPagesPhase::Unlocked, released: None,
    };
    let new_ep = EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, queue: endpoint.queue.skip(1), ..endpoint };
    let threads = v.threads.insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..caller });
    DomainView {
        threads: if v.threads.dom().contains(peer_ptr) {
            threads.insert(peer_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_endpoint_ptr: None,
                state: ThreadState::IPC_TRANSIT { partner: caller_ptr, wait: if peer.state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..peer })
        } else { threads },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
            |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
        endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
    }
}

/// The object a pages entry from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the queue head it meets.
pub open spec fn ipc_pages_enter_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k,
    b: RwLockContainerPtr) -> ThreadU {
    let thread = u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0];
    u.thread_map[u.endpoint_map[thread.endpoint_descriptors[ep_idx as int]->Some_0].queue[0]]
}

/// The view of `b` after a pages rendezvous entered by a cpu of `b` is `ipc_pages_enter_post_view` of its view before.
pub proof fn ipc_pages_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState,
    range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_pages_enter_step_pre(u, cpu_id, ep_idx, waiting_state, range), ipc_pages_enter_step(u, n, cpu_id, ep_idx, waiting_state, range),
    ensures
        domain_view(n, b) == ipc_pages_enter_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, range,
            ipc_pages_enter_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, range, b)),
{
    assert(domain_view(n, b) =~~= ipc_pages_enter_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, range,
        ipc_pages_enter_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, range, b))) by {
        reveal(ipc_pages_enter_post_view); reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_pages_enter_step);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same pages entry, taken by a cpu of `b` in both states with the same queue head, give equal views of
/// `b` afterwards.
pub proof fn ipc_pages_enter_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_enter_step_pre(u1, cpu_id, ep_idx, waiting_state, range), ipc_pages_enter_step(u1, n1, cpu_id, ep_idx, waiting_state, range),
        ipc_pages_enter_step_pre(u2, cpu_id, ep_idx, waiting_state, range), ipc_pages_enter_step(u2, n2, cpu_id, ep_idx, waiting_state, range),
        step_choice(StepLabel::IpcPagesEnter { channel_index: ep_idx, waiting_state, range }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesEnter { channel_index: ep_idx, waiting_state, range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesEnter { channel_index: ep_idx, waiting_state, range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    let ep_ptr = u1.thread_map[caller_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    assert(domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr] && domain_view(u2, b).held_endpoints[caller_ptr][ep_idx as int] == Some(u1.endpoint_map[ep_ptr])) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
    };
    assert(ipc_pages_enter_post_view_inputs(u1, n1, cpu_id, ep_idx, waiting_state, range, b) == ipc_pages_enter_post_view_inputs(u2, n2, cpu_id, ep_idx, waiting_state, range, b)) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
    };
    ipc_pages_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, ep_idx, waiting_state, range, b);
    ipc_pages_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, ep_idx, waiting_state, range, b);
}

/// The step of `ipc_pages_enter_step_lr` preserves isolation.
pub proof fn ipc_pages_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_enter_step_pre(old_u, cpu_id, ep_idx, waiting_state, range),
        ipc_pages_enter_step(old_u, new_u, cpu_id, ep_idx, waiting_state, range),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_pages_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Locking the page tables of a pages rendezvous on a cpu of `a` locks tables of `a` and of its peer outside `b`.
pub proof fn ipc_pages_lock_tables_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_lock_tables_step_pre(old_u, cpu_id, ep_idx, tables),
        ipc_pages_lock_tables_step(old_u, new_u, cpu_id, tables),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after the page tables of a pages rendezvous are locked by a cpu of `b`, from its view `v` before the step and the
/// transit `peer` (`ipc_pages_lock_tables_post_view_inputs`), which fixes the direction of the rendezvous.
#[verifier::opaque]
pub open spec fn ipc_pages_lock_tables_post_view(v: DomainView, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase, peer: ThreadU) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let caller_ptr = cpu.current_thread->Some_0;
    let caller = v.threads[caller_ptr];
    let progress = caller.syscall_progress->Some_0;
    let receives = peer.state->IPC_TRANSIT_wait is Receive;
    let source = if receives { caller.owning_proc } else { peer.owning_proc };
    let target = if receives { peer.owning_proc } else { caller.owning_proc };
    let sp = v.processes[source];
    let tp = v.processes[target];
    let st = sp.pagetable->Some_0;
    let tt = tp.pagetable->Some_0;
    let sr = progress->IpcPages_source_range;
    let tr = progress->IpcPages_target_range;
    let user = spec_v2l4index(sr.start) >= v.kernel_l4_end && spec_v2l4index(tr.start) >= v.kernel_l4_end;
    let locked = SyscallProgress::IpcPages { source_range: sr, target_range: tr, peer: progress->IpcPages_peer, tables, released: None };
    let new_sp = ProcessU { pagetable: Some(PageTableU {
        lock_state: st.lock_state.with_reader(cpu_id),
        pagetable_window_locks: if user { pagetable_window_locks_after_locking_range(st.pagetable_window_locks, sr, cpu_id) } else { st.pagetable_window_locks }, ..st
    }), ..sp };
    let new_tp = ProcessU { pagetable: Some(PageTableU {
        lock_state: if tables is Fill { LockStateU::WriteLocked { writer: cpu_id } } else { tt.lock_state.with_reader(cpu_id) },
        pagetable_window_locks: if user { pagetable_window_locks_after_locking_range(tt.pagetable_window_locks, tr, cpu_id) } else { tt.pagetable_window_locks }, ..tt
    }), ..tp };
    let ps = if v.processes.dom().contains(source) { v.processes.insert(source, new_sp) } else { v.processes };
    DomainView {
        threads: v.threads.insert(caller_ptr, ThreadU { syscall_progress: Some(locked), ..caller }),
        processes: if v.processes.dom().contains(target) { ps.insert(target, new_tp) } else { ps }, ..v
    }
}

/// The object a table lock of a pages rendezvous from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the transit peer.
pub open spec fn ipc_pages_lock_tables_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase, b: RwLockContainerPtr) -> ThreadU {
    u.thread_map[u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcPages_peer]
}

/// The view of `b` after the page tables of a pages rendezvous are locked by a cpu of `b` is `ipc_pages_lock_tables_post_view` of its
/// view before.
pub proof fn ipc_pages_lock_tables_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_pages_lock_tables_step_pre(u, cpu_id, ep_idx, tables), ipc_pages_lock_tables_step(u, n, cpu_id, tables),
    ensures domain_view(n, b) == ipc_pages_lock_tables_post_view(domain_view(u, b), cpu_id, ep_idx, tables, ipc_pages_lock_tables_post_view_inputs(u, n, cpu_id, ep_idx, tables, b)),
{
    let w = domain_view(n, b);
    let p = ipc_pages_lock_tables_post_view(domain_view(u, b), cpu_id, ep_idx, tables, ipc_pages_lock_tables_post_view_inputs(u, n, cpu_id, ep_idx, tables, b));
    assert(w.processes =~= p.processes && w.pci_attached =~~= p.pci_attached) by {
        reveal(ipc_pages_lock_tables_post_view); reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(w =~~= p) by {
        reveal(ipc_pages_lock_tables_post_view); reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
}

/// Equal views of `b` and the same table lock of a pages rendezvous, taken by a cpu of `b` in both states with the same transit peer,
/// give equal views of `b` afterwards.
pub proof fn ipc_pages_lock_tables_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_lock_tables_step_pre(u1, cpu_id, ep_idx, tables), ipc_pages_lock_tables_step(u1, n1, cpu_id, tables),
        ipc_pages_lock_tables_step_pre(u2, cpu_id, ep_idx, tables), ipc_pages_lock_tables_step(u2, n2, cpu_id, tables),
        step_choice(StepLabel::IpcPagesLockTables { channel_index: ep_idx, tables }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesLockTables { channel_index: ep_idx, tables }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesLockTables { channel_index: ep_idx, tables }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr]) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_lock_tables_step_pre);
    };
    ipc_pages_lock_tables_step_implies_domain_view_is_post_view(u1, n1, cpu_id, ep_idx, tables, b);
    ipc_pages_lock_tables_step_implies_domain_view_is_post_view(u2, n2, cpu_id, ep_idx, tables, b);
}

/// The step of `ipc_pages_lock_tables_step_lr` preserves isolation.
pub proof fn ipc_pages_lock_tables_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_lock_tables_step_pre(old_u, cpu_id, ep_idx, tables),
        ipc_pages_lock_tables_step(old_u, new_u, cpu_id, tables),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_lock_tables_step_pre);
    assert({
        &&& new_u.container_map == old_u.container_map && new_u.endpoint_map == old_u.endpoint_map
        &&& new_u.process_map.dom() =~= old_u.process_map.dom() && new_u.thread_map.dom() =~= old_u.thread_map.dom()
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container
            && new_u.thread_map[t].state == old_u.thread_map[t].state
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
            && (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some) && new_u.process_map[p].iommu_table == old_u.process_map[p].iommu_table
            && new_u.process_map[p].pagetable->Some_0.mapping_4k == old_u.process_map[p].pagetable->Some_0.mapping_4k
            && new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
            && new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
    }) by { reveal(ipc_pages_lock_tables_step); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Checking a pages rendezvous on a cpu of `a` records its result and may unlock tables of `a` and of its
/// peer outside `b`.
pub proof fn ipc_pages_check_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_check_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_check_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a pages check by a cpu of `b`, from its view `v` before the step and `inputs`
/// (`ipc_pages_check_post_view_inputs`): the transit peer, which fixes the direction of the rendezvous, and the check result.
#[verifier::opaque]
pub open spec fn ipc_pages_check_post_view(v: DomainView, cpu_id: CpuId, ep_idx: EndpointIdx, inputs: (ThreadU, RetValueType)) -> DomainView {
    let (peer, result) = inputs;
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let caller_ptr = cpu.current_thread->Some_0;
    let caller = v.threads[caller_ptr];
    let progress = caller.syscall_progress->Some_0;
    let receives = peer.state->IPC_TRANSIT_wait is Receive;
    let source = if receives { caller.owning_proc } else { peer.owning_proc };
    let target = if receives { peer.owning_proc } else { caller.owning_proc };
    let sp = v.processes[source];
    let tp = v.processes[target];
    let st = sp.pagetable->Some_0;
    let tt = tp.pagetable->Some_0;
    let sr = progress->IpcPages_source_range;
    let tr = progress->IpcPages_target_range;
    let user = spec_v2l4index(sr.start) >= v.kernel_l4_end && spec_v2l4index(tr.start) >= v.kernel_l4_end;
    let next = if result is Success {
        SyscallProgress::Share4k { source_range: sr, target_range: tr, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: progress->IpcPages_peer } }
    } else { SyscallProgress::IpcPages { source_range: sr, target_range: tr, peer: progress->IpcPages_peer, tables: IpcPagesPhase::Unlocked, released: Some(result) } };
    let new_sp = ProcessU { pagetable: Some(PageTableU {
        lock_state: st.lock_state.without_reader(cpu_id),
        pagetable_window_locks: if user { pagetable_window_locks_after_unlocking_range(st.pagetable_window_locks, sr) } else { st.pagetable_window_locks }, ..st
    }), ..sp };
    let new_tp = ProcessU { pagetable: Some(PageTableU {
        lock_state: tt.lock_state.without_reader(cpu_id),
        pagetable_window_locks: if user { pagetable_window_locks_after_unlocking_range(tt.pagetable_window_locks, tr) } else { tt.pagetable_window_locks }, ..tt
    }), ..tp };
    let ps = if !(result is Success) && v.processes.dom().contains(source) { v.processes.insert(source, new_sp) } else { v.processes };
    DomainView {
        threads: v.threads.insert(caller_ptr, ThreadU { syscall_progress: Some(next), ..caller }),
        processes: if !(result is Success) && v.processes.dom().contains(target) { ps.insert(target, new_tp) } else { ps }, ..v
    }
}

/// The objects a pages check from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the transit peer and the check
/// result.
pub open spec fn ipc_pages_check_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr) -> (ThreadU, RetValueType) {
    (u.thread_map[u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcPages_peer], ipc_pages_check_result(u, cpu_id))
}

/// The view of `b` after a pages check by a cpu of `b` is `ipc_pages_check_post_view` of its view before.
pub proof fn ipc_pages_check_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_pages_check_step_pre(u, cpu_id, ep_idx), ipc_pages_check_step(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_pages_check_post_view(domain_view(u, b), cpu_id, ep_idx, ipc_pages_check_post_view_inputs(u, n, cpu_id, ep_idx, b)),
{
    assert(domain_view(n, b) =~~= ipc_pages_check_post_view(domain_view(u, b), cpu_id, ep_idx, ipc_pages_check_post_view_inputs(u, n, cpu_id, ep_idx, b))) by {
        reveal(ipc_pages_check_post_view); reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same pages check, taken by a cpu of `b` in both states with the same transit peer, peer process, and
/// peer container, give equal views of `b` afterwards.
pub proof fn ipc_pages_check_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_check_step_pre(u1, cpu_id, ep_idx), ipc_pages_check_step(u1, n1, cpu_id),
        ipc_pages_check_step_pre(u2, cpu_id, ep_idx), ipc_pages_check_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcPagesCheck { channel_index: ep_idx }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesCheck { channel_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesCheck { channel_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr]) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_check_step_pre);
    };
    ipc_pages_check_result_oc(u1, u2, cpu_id, ep_idx, b);
    ipc_pages_check_step_implies_domain_view_is_post_view(u1, n1, cpu_id, ep_idx, b);
    ipc_pages_check_step_implies_domain_view_is_post_view(u2, n2, cpu_id, ep_idx, b);
}

/// The step of `ipc_pages_check_step_lr` preserves isolation.
pub proof fn ipc_pages_check_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_check_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_check_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_check_step_pre);
    assert({
        &&& new_u.container_map == old_u.container_map && new_u.endpoint_map == old_u.endpoint_map
        &&& new_u.process_map.dom() =~= old_u.process_map.dom() && new_u.thread_map.dom() =~= old_u.thread_map.dom()
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container
            && new_u.thread_map[t].state == old_u.thread_map[t].state
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
            && (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some) && new_u.process_map[p].iommu_table == old_u.process_map[p].iommu_table
            && new_u.process_map[p].pagetable->Some_0.mapping_4k == old_u.process_map[p].pagetable->Some_0.mapping_4k
            && new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
            && new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
    }) by { reveal(ipc_pages_check_step); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Downgrading the receiver's page table of a pages rendezvous on a cpu of `a` read-locks a table of `a` or of
/// its peer outside `b`.
pub proof fn ipc_pages_downgrade_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_downgrade_step_pre(old_u, cpu_id),
        ipc_pages_downgrade_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after the receiver's page table of a pages rendezvous is downgraded by a cpu of `b`, from its view `v` before the
/// step and the transit `peer` (`ipc_pages_downgrade_post_view_inputs`), which fixes the receiver.
#[verifier::opaque]
pub open spec fn ipc_pages_downgrade_post_view(v: DomainView, cpu_id: CpuId, peer: ThreadU) -> DomainView {
    let caller = v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0];
    let target = if peer.state->IPC_TRANSIT_wait is Receive { peer.owning_proc } else { caller.owning_proc };
    let process = v.processes[target];
    let pt = process.pagetable->Some_0;
    DomainView {
        processes: if v.processes.dom().contains(target) {
            v.processes.insert(target, ProcessU { pagetable: Some(PageTableU { lock_state: pt.lock_state.with_reader(cpu_id), ..pt }), ..process })
        } else { v.processes }, ..v
    }
}

/// The object a downgrade of a pages rendezvous from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the transit peer.
pub open spec fn ipc_pages_downgrade_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> ThreadU {
    u.thread_map[u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->Share4k_origin->IpcPages_peer]
}

/// The view of `b` after a downgrade of a pages rendezvous by a cpu of `b` is `ipc_pages_downgrade_post_view` of its view before.
pub proof fn ipc_pages_downgrade_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_pages_downgrade_step_pre(u, cpu_id), ipc_pages_downgrade_step(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_pages_downgrade_post_view(domain_view(u, b), cpu_id, ipc_pages_downgrade_post_view_inputs(u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= ipc_pages_downgrade_post_view(domain_view(u, b), cpu_id, ipc_pages_downgrade_post_view_inputs(u, n, cpu_id, b))) by {
        reveal(ipc_pages_downgrade_post_view); reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same downgrade of a pages rendezvous, taken by a cpu of `b` in both states with the same transit peer,
/// give equal views of `b` afterwards.
pub proof fn ipc_pages_downgrade_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_downgrade_step_pre(u1, cpu_id), ipc_pages_downgrade_step(u1, n1, cpu_id),
        ipc_pages_downgrade_step_pre(u2, cpu_id), ipc_pages_downgrade_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcPagesDowngrade, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesDowngrade, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesDowngrade, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr]) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_downgrade_step_pre);
    };
    ipc_pages_downgrade_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    ipc_pages_downgrade_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `ipc_pages_downgrade_step_lr` preserves isolation.
pub proof fn ipc_pages_downgrade_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_downgrade_step_pre(old_u, cpu_id),
        ipc_pages_downgrade_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Unlocking the page tables of a shared pages rendezvous on a cpu of `a` unlocks tables of `a` and of its
/// peer outside `b`.
pub proof fn ipc_pages_unlock_tables_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_unlock_tables_step_pre(old_u, cpu_id),
        ipc_pages_unlock_tables_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after the page tables of a shared pages rendezvous are unlocked by a cpu of `b`, from its view `v` before the step
/// and the transit `peer` (`ipc_pages_unlock_tables_post_view_inputs`), which fixes the direction of the rendezvous.
#[verifier::opaque]
pub open spec fn ipc_pages_unlock_tables_post_view(v: DomainView, cpu_id: CpuId, peer: ThreadU) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let caller_ptr = cpu.current_thread->Some_0;
    let caller = v.threads[caller_ptr];
    let progress = caller.syscall_progress->Some_0;
    let receives = peer.state->IPC_TRANSIT_wait is Receive;
    let source = if receives { caller.owning_proc } else { peer.owning_proc };
    let target = if receives { peer.owning_proc } else { caller.owning_proc };
    let sp = v.processes[source];
    let tp = v.processes[target];
    let st = sp.pagetable->Some_0;
    let tt = tp.pagetable->Some_0;
    let sr = progress->Share4k_source_range;
    let tr = progress->Share4k_target_range;
    let released = SyscallProgress::IpcPages {
        source_range: sr, target_range: tr, peer: progress->Share4k_origin->IpcPages_peer, tables: IpcPagesPhase::Unlocked, released: Some(RetValueType::Success),
    };
    let new_sp = ProcessU { pagetable: Some(PageTableU {
        lock_state: st.lock_state.without_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_unlocking_range(st.pagetable_window_locks, sr), ..st
    }), ..sp };
    let new_tp = ProcessU { pagetable: Some(PageTableU {
        lock_state: tt.lock_state.without_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_unlocking_range(tt.pagetable_window_locks, tr), ..tt
    }), ..tp };
    let ps = if v.processes.dom().contains(source) { v.processes.insert(source, new_sp) } else { v.processes };
    DomainView {
        threads: v.threads.insert(caller_ptr, ThreadU { syscall_progress: Some(released), ..caller }),
        processes: if v.processes.dom().contains(target) { ps.insert(target, new_tp) } else { ps }, ..v
    }
}

/// The object a table unlock of a pages rendezvous from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the transit
/// peer.
pub open spec fn ipc_pages_unlock_tables_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> ThreadU {
    u.thread_map[u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->Share4k_origin->IpcPages_peer]
}

/// The view of `b` after the page tables of a shared pages rendezvous are unlocked by a cpu of `b` is `ipc_pages_unlock_tables_post_view`
/// of its view before.
pub proof fn ipc_pages_unlock_tables_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_pages_unlock_tables_step_pre(u, cpu_id), ipc_pages_unlock_tables_step(u, n, cpu_id),
    ensures domain_view(n, b) == ipc_pages_unlock_tables_post_view(domain_view(u, b), cpu_id, ipc_pages_unlock_tables_post_view_inputs(u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= ipc_pages_unlock_tables_post_view(domain_view(u, b), cpu_id, ipc_pages_unlock_tables_post_view_inputs(u, n, cpu_id, b))) by {
        reveal(ipc_pages_unlock_tables_post_view); reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same table unlock of a shared pages rendezvous, taken by a cpu of `b` in both states with the same transit
/// peer, give equal views of `b` afterwards.
pub proof fn ipc_pages_unlock_tables_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_unlock_tables_step_pre(u1, cpu_id), ipc_pages_unlock_tables_step(u1, n1, cpu_id),
        ipc_pages_unlock_tables_step_pre(u2, cpu_id), ipc_pages_unlock_tables_step(u2, n2, cpu_id),
        step_choice(StepLabel::IpcPagesUnlockTables, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesUnlockTables, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesUnlockTables, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr]) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_pages_unlock_tables_step_pre);
    };
    ipc_pages_unlock_tables_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    ipc_pages_unlock_tables_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `ipc_pages_unlock_tables_step_lr` preserves isolation.
pub proof fn ipc_pages_unlock_tables_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_unlock_tables_step_pre(old_u, cpu_id),
        ipc_pages_unlock_tables_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_unlock_tables_step_pre);
    assert({
        &&& new_u.container_map == old_u.container_map && new_u.endpoint_map == old_u.endpoint_map
        &&& new_u.process_map.dom() =~= old_u.process_map.dom() && new_u.thread_map.dom() =~= old_u.thread_map.dom()
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container
            && new_u.thread_map[t].state == old_u.thread_map[t].state
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
            && (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some) && new_u.process_map[p].iommu_table == old_u.process_map[p].iommu_table
            && new_u.process_map[p].pagetable->Some_0.mapping_4k == old_u.process_map[p].pagetable->Some_0.mapping_4k
            && new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
            && new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
    }) by { reveal(ipc_pages_unlock_tables_step); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Finishing a pages rendezvous on a cpu of `a` schedules its transit peer outside `b` and unlocks the channel at the
/// running thread's descriptor `ep_idx`.
pub proof fn ipc_pages_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_exit_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_exit_step(old_u, new_u, cpu_id, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same pages finish, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn ipc_pages_finish_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ipc_pages_exit_step_pre(u1, cpu_id, ep_idx), ipc_pages_exit_step(u1, n1, cpu_id, ep_idx),
        ipc_pages_exit_step_pre(u2, cpu_id, ep_idx), ipc_pages_exit_step(u2, n2, cpu_id, ep_idx),
        step_choice(StepLabel::IpcPagesFinish { channel_index: ep_idx }, u1, n1, cpu_id, b) == step_choice(StepLabel::IpcPagesFinish { channel_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IpcPagesFinish { channel_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let caller_ptr = cpu.current_thread->Some_0;
        let caller = v.threads[caller_ptr];
        let progress = caller.syscall_progress->Some_0;
        let peer_ptr = progress->IpcPages_peer;
        let peer = v.threads[peer_ptr];
        let ep_ptr = caller.endpoint_descriptors[ep_idx as int]->Some_0;
        let new_ep = EndpointU { lock_state: LockStateU::Unlocked, ..v.held_endpoints[caller_ptr][ep_idx as int]->Some_0 };
        let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
        let pc = v.containers[peer.owning_container];
        let threads = v.threads.insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..caller });
        DomainView {
            containers: if v.threads.dom().contains(peer_ptr) {
                v.containers.insert(peer.owning_container, ContainerU { scheduler: pc.scheduler.update(wake_cpu as int, pc.scheduler[wake_cpu as int].push(peer_ptr)), ..pc })
            } else { v.containers },
            threads: if v.threads.dom().contains(peer_ptr) {
                threads.insert(peer_ptr, ThreadU { lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None,
                    ipc_payload: IpcPayload::Empty, error_code: Some(progress->IpcPages_released->Some_0), ..peer })
            } else { threads },
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                |i: int| if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) { Some(new_ep) } else { v.held_endpoints[t][i] })),
            endpoints: if v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, new_ep) } else { v.endpoints },
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `ipc_pages_finish_step_lr` preserves isolation.
pub proof fn ipc_pages_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_exit_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_exit_step(old_u, new_u, cpu_id, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step);
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let peer = old_u.thread_map[caller].syscall_progress->Some_0->IpcPages_peer;
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.container_map[c]] new_u.container_map[c].subtree_set == old_u.container_map[c].subtree_set);
    assert(new_u.container_map.dom() =~= old_u.container_map.dom());
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container);
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] t != peer ==> new_u.thread_map[t].state == old_u.thread_map[t].state);
    assert(!(new_u.thread_map[peer].state is IPC_TRANSIT));
    assert(new_u.endpoint_map.dom() =~= old_u.endpoint_map.dom());
    assert(forall|e: RwLockEndpointPtr| #![trigger new_u.endpoint_map[e]]
        new_u.endpoint_map[e].owning_threads == old_u.endpoint_map[e].owning_threads && new_u.endpoint_map[e].queue == old_u.endpoint_map[e].queue);
    assert(domains_disjoint(new_u, a, b));
    assert(endpoint_iso(new_u, a, b));
    assert(inflight_iso(new_u, a, b) && inflight_iso(new_u, b, a));
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The IPC entry rejection of a running cpu of `b` reads only the view of `b` and whether the head of the
/// endpoint queue, the peer, is killed.
pub proof fn ipc_entry_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, blocking: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        edp_idx_valid(ep_idx),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
            let peer = u1.endpoint_map[thread.endpoint_descriptors[ep_idx as int]->Some_0].queue[0];
            u1.thread_map[peer].killed == u2.thread_map[peer].killed
        }),
    ensures ipc_entry_result(u1, cpu_id, ep_idx, waiting_state, blocking) == ipc_entry_result(u2, cpu_id, ep_idx, waiting_state, blocking),
{
    reveal(ipc_entry_result);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(cpu.current_process->Some_0) && v1.processes[cpu.current_process->Some_0] == v2.processes[cpu.current_process->Some_0]
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.held_endpoints.dom().contains(thrd_ptr) && v1.held_endpoints[thrd_ptr][ep_idx as int] == v2.held_endpoints[thrd_ptr][ep_idx as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The reply rejection of a cpu of `b` reads only the view of `b` and whether its recorded caller is killed.
pub proof fn ipc_reply_entry_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        edp_idx_valid(ep_idx),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
            u1.thread_map[thread.caller->Some_0].killed == u2.thread_map[thread.caller->Some_0].killed
        }),
    ensures ipc_reply_and_receive_entry_result(u1, cpu_id, ep_idx) == ipc_reply_and_receive_entry_result(u2, cpu_id, ep_idx),
{
    reveal(ipc_reply_and_receive_entry_result);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.held_endpoints.dom().contains(thrd_ptr) && v1.held_endpoints[thrd_ptr][ep_idx as int] == v2.held_endpoints[thrd_ptr][ep_idx as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The caller PCID result of a running cpu of `b` reads only the view of `b`: the recorded caller shares the running thread's
/// container, and so does its process while it waits for the reply.
pub proof fn caller_pcid_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures caller_pcid_syscall_result(u1, cpu_id) == caller_pcid_syscall_result(u2, cpu_id),
{
    reveal(page_fault_caller_entry_result);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        let caller_ptr = u1.thread_map[thrd_ptr].caller->Some_0;
        let prc_ptr = u1.thread_map[caller_ptr].owning_proc;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& u1.thread_map[thrd_ptr].caller is Some ==> v1.threads.dom().contains(caller_ptr) && v1.threads[caller_ptr] == v2.threads[caller_ptr]
        &&& page_fault_caller_entry_result(u1, cpu_id) is None ==> v1.processes.dom().contains(prc_ptr) && v1.processes[prc_ptr] == v2.processes[prc_ptr]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); reveal(kernel_u_thread_ownership_wf); };
}

/// The acceptance result of a cpu of `b` reads only the view of `b` and the payload of the calling head.
pub proof fn ipc_accept_call_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        ipc_accept_call_step_pre(u1, cpu_id, ep_idx),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
            let peer_ptr = u1.endpoint_map[thread.endpoint_descriptors[ep_idx as int]->Some_0].queue[0];
            u1.thread_map[peer_ptr].ipc_payload == u2.thread_map[peer_ptr].ipc_payload
        }),
    ensures ipc_accept_call_result(u1, cpu_id, ep_idx) == ipc_accept_call_result(u2, cpu_id, ep_idx),
{
    reveal(ipc_accept_call_step_pre); reveal(ipc_endpoint_at_entry);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.held_endpoints.dom().contains(thrd_ptr) && v1.held_endpoints[thrd_ptr][ep_idx as int] == v2.held_endpoints[thrd_ptr][ep_idx as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The rendezvous result of a cpu of `b` reads only the view of `b`, the queue head it meets, the cpu a
/// Cpu payload hands over, and the head's process when a PCI function is sent either way: the sender's function array
/// and the receiver's array size decide the result.
pub proof fn ipc_rendezvous_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        ipc_rendezvous_step_pre(u1, cpu_id, ep_idx, waiting_state, payload),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
            let peer_ptr = u1.endpoint_map[thread.endpoint_descriptors[ep_idx as int]->Some_0].queue[0];
            let sent = if waiting_state is SENDING { payload } else { u1.thread_map[peer_ptr].ipc_payload };
            &&& u1.thread_map[peer_ptr] == u2.thread_map[peer_ptr]
            &&& sent matches IpcPayload::Cpu { cpu_id: transfer } ==> u1.cpu_array[transfer as int] == u2.cpu_array[transfer as int]
            &&& sent is Pci ==> u1.process_map[u1.thread_map[peer_ptr].owning_proc] == u2.process_map[u1.thread_map[peer_ptr].owning_proc]
        }),
    ensures ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload) == ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload),
{
    reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        let prc_ptr = u1.thread_map[thrd_ptr].owning_proc;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.held_endpoints.dom().contains(thrd_ptr) && v1.held_endpoints[thrd_ptr][ep_idx as int] == v2.held_endpoints[thrd_ptr][ep_idx as int]
        &&& v1.processes.dom().contains(prc_ptr) && v1.processes[prc_ptr] == v2.processes[prc_ptr]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The endpoint transfer result of a cpu of `b` reads only the view of `b`, the peer, and either the peer's
/// payload endpoint when the peer sends or the peer's container when the caller sends.
pub proof fn ipc_endpoint_finish_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        ipc_endpoint_exit_step_pre(u1, cpu_id),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let progress = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0;
            let peer = u1.thread_map[progress->IpcEndpoint_peer];
            let source_endpoint = peer.endpoint_descriptors[peer.ipc_payload->Endpoint_endpoint_index as int]->Some_0;
            &&& peer == u2.thread_map[progress->IpcEndpoint_peer]
            &&& progress->IpcEndpoint_caller_sends ==> u1.container_map[peer.owning_container] == u2.container_map[peer.owning_container]
            &&& !progress->IpcEndpoint_caller_sends ==> u1.endpoint_map[source_endpoint] == u2.endpoint_map[source_endpoint]
        }),
    ensures ipc_endpoint_finish_result(u1, cpu_id) == ipc_endpoint_finish_result(u2, cpu_id),
{
    reveal(ipc_endpoint_exit_step_pre);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        let thread = u1.thread_map[thrd_ptr];
        let source_index = thread.syscall_progress->Some_0->IpcEndpoint_payload_index;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.held_endpoints.dom().contains(thrd_ptr) && v1.held_endpoints[thrd_ptr][source_index as int] == v2.held_endpoints[thrd_ptr][source_index as int]
        &&& thread.owning_container == cpu.owning_container && v1.containers.dom().contains(thread.owning_container)
        &&& v1.containers[thread.owning_container] == v2.containers[thread.owning_container]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The pages check result of a cpu of `b` reads only the view of `b`, the peer, the peer's process, and the
/// peer's container.
pub proof fn ipc_pages_check_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        kernel_u_ownership_wf(u2),
        steps_in_domain(u1, cpu_id, b),
        ipc_pages_check_step_pre(u1, cpu_id, ep_idx),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let peer_ptr = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcPages_peer;
            let peer = u1.thread_map[peer_ptr];
            &&& u2.thread_map.dom().contains(peer_ptr) && peer == u2.thread_map[peer_ptr]
            &&& u1.process_map[peer.owning_proc] == u2.process_map[peer.owning_proc]
            &&& u1.container_map[peer.owning_container] == u2.container_map[peer.owning_container]
        }),
    ensures ipc_pages_check_result(u1, cpu_id) == ipc_pages_check_result(u2, cpu_id),
{
    reveal(kernel_u_container_tree_wf);
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thrd_ptr = cpu.current_thread->Some_0;
        let thread = u1.thread_map[thrd_ptr];
        let peer_container = u1.thread_map[thread.syscall_progress->Some_0->IpcPages_peer].owning_container;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
        &&& v1.processes.dom().contains(thread.owning_proc) && v1.processes[thread.owning_proc] == v2.processes[thread.owning_proc]
        &&& thread.owning_container == cpu.owning_container && v1.containers.dom().contains(thread.owning_container)
        &&& v1.containers[thread.owning_container] == v2.containers[thread.owning_container]
        &&& u2.container_map.dom().contains(thread.owning_container)
        &&& u1.container_map.dom().contains(peer_container) && u2.container_map.dom().contains(peer_container)
    }) by { reveal(ipc_pages_check_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
}
} // verus!
