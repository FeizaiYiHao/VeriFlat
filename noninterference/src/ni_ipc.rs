use vstd::prelude::*;
use crate::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_caller_pcid_spec::*, syscall_ipc_page_fault_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_spec::*};

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn ipc_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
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
            &&& sent matches IPCPayLoad::Cpu { cpu_id: transfer } ==> u1.cpu_array[transfer as int] == u2.cpu_array[transfer as int]
            &&& sent is Pci ==> u1.process_map[u1.thread_map[peer_ptr].owning_proc] == u2.process_map[u1.thread_map[peer_ptr].owning_proc]
        },
        _ => true,
    }
}

/// Blocking a running thread of `a` on an endpoint it holds leaves the view of `b` unchanged.
pub proof fn ipc_block_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_block_step_pre(old_u, cpu_id, ep_idx, waiting_state),
        ipc_block_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_ipc_block_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The step of `ipc_block_step_lr` preserves isolation.
pub proof fn ipc_block_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_block_step_pre(old_u, cpu_id, ep_idx, waiting_state),
        ipc_block_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload, flushed_default_pcid),
    ensures isolated(new_u, a, b),
{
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
pub proof fn ipc_rendezvous_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_rendezvous_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload),
        ipc_rendezvous_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_pci_ownership_wf); }

/// The view of `b` after a rendezvous taken by a cpu of `b`, from its view `v` before the step and `inputs`
/// (`ipc_rendezvous_post_view_inputs`): the peer, the handed-over cpu, the peer's process for a PCI handover, the new DID of a
/// PCI sender in `b`, and the caller's result.
#[verifier::opaque]
pub open spec fn ipc_rendezvous_post_view(v: DomainView, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad,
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
        state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IPCPayLoad::Empty, error_code: Some(ipc_peer_result(payload, result, peer.state)), ..peer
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
pub open spec fn ipc_rendezvous_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad,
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
    payload: IPCPayLoad, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        ipc_rendezvous_step_pre(u, cpu_id, ep_idx, waiting_state, payload), ipc_rendezvous_step(u, n, cpu_id, ep_idx, waiting_state, payload),
    ensures
        domain_view(n, b) == ipc_rendezvous_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, payload,
            ipc_rendezvous_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, payload, b)),
{
    assert(domain_view(n, b) =~~= ipc_rendezvous_post_view(domain_view(u, b), cpu_id, ep_idx, waiting_state, payload,
        ipc_rendezvous_post_view_inputs(u, n, cpu_id, ep_idx, waiting_state, payload, b))) by {
        reveal(ipc_rendezvous_post_view); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(kernel_u_ipc_rendezvous_changed);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_pci_ownership_wf);
    };
}

/// Equal views of `b` and the same rendezvous, taken by a cpu of `b` in both states with the same peer, handed-over cpu, and,
/// for a PCI handover, peer process, give equal views of `b` afterwards. A PCI sender of `b` re-anchors its IOMMU table at the
/// least remaining attached function of its own, which its view fixes.
pub proof fn ipc_rendezvous_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, b: RwLockContainerPtr)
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
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    let ep_ptr = u1.thread_map[caller_ptr].endpoint_descriptors[ep_idx as int]->Some_0;
    let bdf = (payload->Pci_bus as usize, payload->Pci_dev as usize, payload->Pci_fun as usize);
    let i1 = ipc_rendezvous_post_view_inputs(u1, n1, cpu_id, ep_idx, waiting_state, payload, b);
    let i2 = ipc_rendezvous_post_view_inputs(u2, n2, cpu_id, ep_idx, waiting_state, payload, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads[caller_ptr] == u1.thread_map[caller_ptr] && domain_view(u2, b).held_endpoints[caller_ptr][ep_idx as int] == Some(u1.endpoint_map[ep_ptr])) by {
        reveal(kernel_u_cpu_ownership_wf); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre);
    };
    assert(i1 == i2) by {
        assert(ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload) == ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload)) by {
            ipc_rendezvous_result_oc(u1, u2, cpu_id, ep_idx, waiting_state, payload, b);
        };
        assert(i1.0 == i2.0 && i1.1 == i2.1 && i1.2 == i2.2 && i1.4 == i2.4
            && ipc_pci_transfer(u1, cpu_id, ep_idx, waiting_state, payload, ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload))
                == ipc_pci_transfer(u2, cpu_id, ep_idx, waiting_state, payload, ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload))) by {
            reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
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
                assert(u1.process_map[sender].pagetable is Some && fs.dom().contains(bdf)) by { reveal(kernel_u_ipc_rendezvous_changed); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); };
                assert(att1 == att2 && att1[bdf] == u1.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int]
                    && att2[bdf] == u2.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int]);
                assert(d1 == d2) by {
                    reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_pci_ownership_wf);
                    if d1 is Some && u1.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && u1.process_map[sender].iommu_table->Some_0.did == Some(pci_bdf_did(bdf.0, bdf.1, bdf.2)) {
                        let a = pci_bdf_of_did(d1->Some_0);
                        assert(pci_bdf_valid(a.0, a.1, a.2) && pci_bdf_did(a.0, a.1, a.2) == d1->Some_0) by (nonlinear_arith) requires vtd_domain_id_valid(d1->Some_0), a == pci_bdf_of_did(d1->Some_0);
                        assert(fs.dom().contains(a) && att1[a] == att2[a] && u2.iommu_root_table.owners[a.0 as int][a.1 as int][a.2 as int] == Some(sender));
                    }
                    if d2 is Some && u2.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && u2.process_map[sender].iommu_table->Some_0.did == Some(pci_bdf_did(bdf.0, bdf.1, bdf.2)) {
                        let a = pci_bdf_of_did(d2->Some_0);
                        assert(pci_bdf_valid(a.0, a.1, a.2) && pci_bdf_did(a.0, a.1, a.2) == d2->Some_0) by (nonlinear_arith) requires vtd_domain_id_valid(d2->Some_0), a == pci_bdf_of_did(d2->Some_0);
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
pub proof fn ipc_rendezvous_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_rendezvous_step_pre(old_u, cpu_id, ep_idx, waiting_state, payload),
        ipc_rendezvous_step(old_u, new_u, cpu_id, ep_idx, waiting_state, payload),
    ensures isolated(new_u, a, b),
{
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
{ reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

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
{ reveal(kernel_u_ipc_accept_call_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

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
{ reveal(kernel_u_ipc_reply_handoff_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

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
        ipc_reply_dangling_caller_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_dangling_caller_taken_over_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_dangling_caller_step_pre); reveal(ipc_step_pre); reveal(ipc_reply_dangling_caller_taken_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The step of `ipc_reply_dangling_caller_taken_over_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_step_pre(old_u, cpu_id, ep_idx),
        ipc_reply_dangling_caller_taken_over_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_dangling_caller_step_pre); reveal(ipc_step_pre); reveal(ipc_reply_dangling_caller_taken_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A reply that wakes the caller of a running thread of `a` touches only that thread, its caller, which shares its container,
/// and the scheduler of that container, so it leaves the view of `b` unchanged.
pub proof fn ipc_reply_wake_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, payload: IPCPayLoad, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_step_pre(old_u, cpu_id),
        ipc_reply_wake_step(old_u, new_u, cpu_id, payload),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `ipc_reply_wake_step_lr` preserves isolation.
pub proof fn ipc_reply_wake_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, payload: IPCPayLoad, a: RwLockContainerPtr, b: RwLockContainerPtr)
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
        ipc_reply_wake_dangling_caller_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_taken_over_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_wake_dangling_caller_step_pre); reveal(ipc_reply_dangling_caller_taken_over_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The step of `ipc_reply_wake_dangling_caller_taken_over_step_lr` preserves isolation.
pub proof fn ipc_reply_wake_dangling_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_wake_dangling_caller_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_taken_over_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_wake_dangling_caller_step_pre); reveal(ipc_reply_dangling_caller_taken_over_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Releasing the cpu and the running thread of `a` after a reply to a dangling thread touches only those two, so it leaves
/// the view of `b` unchanged.
pub proof fn ipc_reply_dangling_caller_released_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_held_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_released_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_dangling_caller_held_step_pre); reveal(ipc_reply_dangling_caller_released_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `ipc_reply_dangling_caller_released_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_released_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_held_step_pre(old_u, cpu_id),
        ipc_reply_dangling_caller_released_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_dangling_caller_held_step_pre); reveal(ipc_reply_dangling_caller_released_step); reveal(kernel_u_cpu_ownership_wf);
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
        ipc_reply_dangling_caller_held_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(ipc_reply_dangling_caller_held_step_pre); reveal(kernel_u_cpu_ownership_wf);
    if kernel_u_killed_descriptor_dropped(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_caller_woken(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_caller_woken);
        let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_caller_taken_over(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_caller_taken_over);
        let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id) {
        reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_object_page_owner_wf);
        let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
    } else {
        reveal(kernel_u_killed_endpoint_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
        let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
        assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != old_u.thread_map[t].endpoint_descriptors[j]);
            if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
    }
}

/// The step of `ipc_reply_dangling_reclaimed_step_lr` preserves isolation. A reclaimed dangling thread holds no endpoint in the
/// well-formed state after the step, and a released endpoint has no waiting thread.
pub proof fn ipc_reply_dangling_reclaimed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_reply_dangling_caller_held_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container),
        kernel_u_ownership_wf(new_u),
    ensures isolated(new_u, a, b),
{
    if kernel_u_killed_descriptor_dropped(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_descriptor_dropped);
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
    } else if kernel_u_killed_caller_woken(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_caller_woken);
        let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
        assert forall|t: RwLockThreadPtr| #![trigger woken.contains(t)] woken.contains(t) implies isolated(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
    } else if kernel_u_killed_caller_taken_over(old_u, new_u, cpu_id) {
        reveal(kernel_u_killed_caller_taken_over);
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
        reveal(kernel_u_killed_endpoint_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf);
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
{ reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(ipc_endpoint_transit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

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
    reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(ipc_endpoint_transit_step);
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
        ipc_endpoint_finish_step_pre(old_u, cpu_id),
        ipc_endpoint_finish_step(old_u, new_u, cpu_id),
        peer == old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_peer,
        payload == old_u.thread_map[peer].endpoint_descriptors[old_u.thread_map[peer].ipc_payload->Endpoint_endpoint_index as int]->Some_0,
        !old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0->IpcEndpoint_caller_sends
            && !in_domain(old_u, a, old_u.thread_map[peer].owning_container) ==> forall|t: RwLockThreadPtr, i: EndpointIdx|
            #![trigger old_u.endpoint_map[payload].owning_threads.contains((t, i))]
            old_u.endpoint_map[payload].owning_threads.contains((t, i)) ==> !in_domain(old_u, b, old_u.thread_map[t].owning_container),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_endpoint_finish_step_pre); reveal(ipc_endpoint_finish_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The step of `ipc_endpoint_finish_step_lr` preserves isolation. When the running thread receives from a peer outside
/// `a`, no thread of `b` holds or waits on `payload`.
pub proof fn ipc_endpoint_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, peer: RwLockThreadPtr, payload: RwLockEndpointPtr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_endpoint_finish_step_pre(old_u, cpu_id),
        ipc_endpoint_finish_step(old_u, new_u, cpu_id),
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
            } else { old_u.cpu_array[cpu_id as int].current_thread->Some_0 })) by { reveal(ipc_endpoint_finish_step_pre); reveal(ipc_endpoint_finish_step); };
    reveal(ipc_endpoint_finish_step_pre); reveal(ipc_endpoint_finish_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_container_tree_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Entering a pages rendezvous on a cpu of `a` locks only objects of `a`, the queue head of a channel its running thread
/// holds, which is outside `b`, and that channel, and moves the head into transit with the running thread as its partner.
pub proof fn ipc_pages_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_enter_step_pre(old_u, cpu_id, ep_idx, waiting_state, range),
        ipc_pages_enter_step(old_u, new_u, cpu_id, ep_idx, waiting_state, range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(ipc_pages_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The step of `ipc_pages_enter_step_lr` preserves isolation.
pub proof fn ipc_pages_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_enter_step_pre(old_u, cpu_id, ep_idx, waiting_state, range),
        ipc_pages_enter_step(old_u, new_u, cpu_id, ep_idx, waiting_state, range),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre); reveal(ipc_pages_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Locking the page tables of a pages rendezvous on a cpu of `a` locks tables of `a` and of its peer outside `b`.
pub proof fn ipc_pages_lock_tables_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesTables, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_lock_tables_step_pre(old_u, cpu_id, ep_idx, tables),
        ipc_pages_lock_tables_step(old_u, new_u, cpu_id, tables),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `ipc_pages_lock_tables_step_lr` preserves isolation.
pub proof fn ipc_pages_lock_tables_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, tables: IpcPagesTables, a: RwLockContainerPtr, b: RwLockContainerPtr)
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
        ipc_pages_finish_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_finish_step(old_u, new_u, cpu_id, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_pages_finish_step_pre); reveal(ipc_pages_finish_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The step of `ipc_pages_finish_step_lr` preserves isolation.
pub proof fn ipc_pages_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ipc_pages_finish_step_pre(old_u, cpu_id, ep_idx),
        ipc_pages_finish_step(old_u, new_u, cpu_id, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_pages_finish_step_pre); reveal(ipc_pages_finish_step);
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
    ensures ipc_reply_entry_result(u1, cpu_id, ep_idx) == ipc_reply_entry_result(u2, cpu_id, ep_idx),
{
    reveal(ipc_reply_entry_result);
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
    ensures caller_pcid_result(u1, cpu_id) == caller_pcid_result(u2, cpu_id),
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
    reveal(ipc_accept_call_step_pre); reveal(ipc_step_pre);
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
pub proof fn ipc_rendezvous_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, waiting_state: ThreadState, payload: IPCPayLoad, b: RwLockContainerPtr)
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
            &&& sent matches IPCPayLoad::Cpu { cpu_id: transfer } ==> u1.cpu_array[transfer as int] == u2.cpu_array[transfer as int]
            &&& sent is Pci ==> u1.process_map[u1.thread_map[peer_ptr].owning_proc] == u2.process_map[u1.thread_map[peer_ptr].owning_proc]
        }),
    ensures ipc_rendezvous_result(u1, cpu_id, ep_idx, waiting_state, payload) == ipc_rendezvous_result(u2, cpu_id, ep_idx, waiting_state, payload),
{
    reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre);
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
        ipc_endpoint_finish_step_pre(u1, cpu_id),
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
    reveal(ipc_endpoint_finish_step_pre);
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
