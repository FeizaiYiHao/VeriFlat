use vstd::prelude::*;
use crate::*;
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn pci_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn pci_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        StepLabel::PciClaim { bus, device, function } =>
            u1.iommu_root_table.attached[bus as int][device as int][function as int] == u2.iommu_root_table.attached[bus as int][device as int][function as int],
        _ => true,
    }
}

/// Attaching a PCI function of the running process of a cpu of `a` changes only that function's attached bit and, on
/// first attach, the DID of that process's IOMMU table; no process of `b` owns the function or is that process, so the
/// view of `b` is unchanged.
pub proof fn pci_attach_dma_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        pci_attach_dma_step_pre(old_u, cpu_id, bus, device, function),
        pci_attach_dma_step(old_u, new_u, cpu_id, bus, device, function),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_pci_attach_dma_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf); }

/// The view of `b` after a `pci_attach_dma` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn pci_attach_dma_post_view(v: DomainView, cpu_id: CpuId, bus: usize, device: usize, function: usize) -> DomainView {
    let p = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
    let process = v.processes[p];
    let table = process.it->Some_0;
    let did = match table.did { Some(did) => did, None => pci_bdf_flat_index(bus, device, function) };
    DomainView {
        processes: v.processes.insert(p, ProcessU { it: Some(PageTableU { did: Some(did), ..table }), ..process }),
        pci_attached: v.pci_attached.insert(p, v.pci_attached[p].insert((bus, device, function), true)), ..v
    }
}

/// The view of `b` after a `pci_attach_dma` step on a cpu of `b` is `pci_attach_dma_post_view` of its view before.
pub proof fn pci_attach_dma_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, bus: usize, device: usize,
    function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        pci_attach_dma_step_pre(u, cpu_id, bus, device, function), pci_attach_dma_step(u, n, cpu_id, bus, device, function),
    ensures domain_view(n, b) == pci_attach_dma_post_view(domain_view(u, b), cpu_id, bus, device, function),
{
    pci_attach_dma_step_implies_view_processes_are_post_view(u, n, cpu_id, bus, device, function, b);
    pci_attach_dma_step_implies_view_other_fields_are_post_view(u, n, cpu_id, bus, device, function, b);
    assert(domain_view(n, b) =~~= pci_attach_dma_post_view(domain_view(u, b), cpu_id, bus, device, function));
}

/// The processes and attached PCI functions of the view of `b` after the step are those of its post view (one part of
/// `pci_attach_dma_step_implies_domain_view_is_post_view`).
proof fn pci_attach_dma_step_implies_view_processes_are_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, bus: usize, device: usize,
    function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        pci_attach_dma_step_pre(u, cpu_id, bus, device, function), pci_attach_dma_step(u, n, cpu_id, bus, device, function),
    ensures ({
        let w = domain_view(n, b);
        let v = pci_attach_dma_post_view(domain_view(u, b), cpu_id, bus, device, function);
        w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
    }),
{
    reveal(pci_attach_dma_post_view); reveal(kernel_u_pci_attach_dma_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf);
}

/// The containers, threads, endpoints, held endpoints, cpus, kernel L4 end, and BAR table of the view of `b` after the step are those of its post view (one part of
/// `pci_attach_dma_step_implies_domain_view_is_post_view`).
proof fn pci_attach_dma_step_implies_view_other_fields_are_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, bus: usize, device: usize,
    function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        pci_attach_dma_step_pre(u, cpu_id, bus, device, function), pci_attach_dma_step(u, n, cpu_id, bus, device, function),
        ({
            let w = domain_view(n, b);
            let v = pci_attach_dma_post_view(domain_view(u, b), cpu_id, bus, device, function);
            w.processes =~= v.processes && w.pci_attached =~~= v.pci_attached
        }),
    ensures ({
        let w = domain_view(n, b);
        let v = pci_attach_dma_post_view(domain_view(u, b), cpu_id, bus, device, function);
        w.containers =~= v.containers && w.threads =~= v.threads && w.endpoints =~= v.endpoints && w.held_endpoints =~~= v.held_endpoints && w.cpus =~= v.cpus && w.kernel_l4_end == v.kernel_l4_end && w.pci_bars == v.pci_bars
    }),
{
    reveal(pci_attach_dma_post_view); reveal(kernel_u_pci_attach_dma_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf);
}

/// Equal views of `b` and the same attach, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the new DID
/// is the table's own or the function's candidate DID.
pub proof fn pci_attach_dma_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bus: usize, device: usize, function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        pci_attach_dma_step_pre(u1, cpu_id, bus, device, function), pci_attach_dma_step(u1, n1, cpu_id, bus, device, function),
        pci_attach_dma_step_pre(u2, cpu_id, bus, device, function), pci_attach_dma_step(u2, n2, cpu_id, bus, device, function),
        step_choice(StepLabel::PciAttach { bus, device, function }, u1, n1, cpu_id, b) == step_choice(StepLabel::PciAttach { bus, device, function }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::PciAttach { bus, device, function }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    pci_attach_dma_step_implies_domain_view_is_post_view(u1, n1, cpu_id, bus, device, function, b);
    pci_attach_dma_step_implies_domain_view_is_post_view(u2, n2, cpu_id, bus, device, function, b);
}

/// The step of `pci_attach_dma_step_lr` preserves isolation.
pub proof fn pci_attach_dma_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        pci_attach_dma_step_pre(old_u, cpu_id, bus, device, function),
        pci_attach_dma_step(old_u, new_u, cpu_id, bus, device, function),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_pci_attach_dma_changed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The attach result of a running cpu of `b` reads only the view of `b`.
pub proof fn pci_attach_dma_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures pci_attach_dma_syscall_result(u1, cpu_id, bus, device, function) == pci_attach_dma_syscall_result(u2, cpu_id, bus, device, function),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        let p = cpu.current_prc->Some_0;
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(p) && v1.processes[p] == v2.processes[p]
        &&& u1.prc_mp[p].pt is Some
        &&& v1.pci_attached.dom().contains(p) && v1.pci_attached[p] == v2.pci_attached[p]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
    let p = u1.cpu_arr[cpu_id as int].current_prc->Some_0;
    if u1.prc_mp[p].pt->Some_0.pci_functions.dom().contains((bus, device, function)) {
        assert(domain_view(u1, b).pci_attached[p].dom().contains((bus, device, function)));
        assert(u1.iommu_root_table.attached[bus as int][device as int][function as int] == domain_view(u1, b).pci_attached[p][(bus, device, function)]);
        assert(u2.iommu_root_table.attached[bus as int][device as int][function as int] == domain_view(u2, b).pci_attached[p][(bus, device, function)]);
    }
}

/// Claiming an unowned PCI function on a cpu of `a` adds it to the array of the running process, a process of `a`, and makes that
/// process its root-table owner; root-table owners are in no domain view, and no process of `b` holds the unowned function.
pub proof fn pci_claim_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        pci_claim_step_pre(old_u, cpu_id, bus, device, function),
        pci_claim_step(old_u, new_u, cpu_id, bus, device, function),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_pci_claim_changed); reveal(kernel_u_cpu_ownership_wf);
    let prc_ptr = old_u.cpu_arr[cpu_id as int].current_prc->Some_0;
    assert(in_domain(old_u, a, old_u.prc_mp[prc_ptr].owning_ctn));
    assert(new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
    assert(forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] p != prc_ptr ==> new_u.prc_mp[p] == old_u.prc_mp[p]);
    assert(new_u.prc_mp[prc_ptr].owning_ctn == old_u.prc_mp[prc_ptr].owning_ctn);
    assert(domain_view(new_u, b).processes =~= domain_view(old_u, b).processes);
    assert(domain_view(new_u, b).pci_attached =~= domain_view(old_u, b).pci_attached);
}

/// Equal views of `b` and the same claim, taken by a cpu of `b` in both states with the same attached bit of the claimed function,
/// which no process holds, give equal views of `b` afterwards.
pub proof fn pci_claim_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bus: usize, device: usize, function: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        pci_claim_step_pre(u1, cpu_id, bus, device, function), pci_claim_step(u1, n1, cpu_id, bus, device, function),
        pci_claim_step_pre(u2, cpu_id, bus, device, function), pci_claim_step(u2, n2, cpu_id, bus, device, function),
        step_choice(StepLabel::PciClaim { bus, device, function }, u1, n1, cpu_id, b) == step_choice(StepLabel::PciClaim { bus, device, function }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::PciClaim { bus, device, function }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, attached: bool| {
        let p = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
        let process = v.processes[p];
        let table = process.pt->Some_0;
        DomainView {
            processes: v.processes.insert(p, ProcessU { pt: Some(PageTableU { pci_functions: table.pci_functions.insert((bus, device, function), 0), ..table }), ..process }),
            pci_attached: v.pci_attached.insert(p, v.pci_attached[p].insert((bus, device, function), attached)), ..v
        }
    };
    let attached = u1.iommu_root_table.attached[bus as int][device as int][function as int];
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), attached)) by { reveal(kernel_u_pci_claim_changed); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), attached)) by { reveal(kernel_u_pci_claim_changed); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `pci_claim_step_lr` preserves isolation.
pub proof fn pci_claim_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        pci_claim_step_pre(old_u, cpu_id, bus, device, function),
        pci_claim_step(old_u, new_u, cpu_id, bus, device, function),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_pci_claim_changed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The claim result of a running cpu of `b`, a domain disjoint from some domain `a`, reads only the view of `b`: only the root
/// container's root process passes the root-process check, and the root container has every other container in its subtree, so it
/// lies in no domain disjoint from another.
pub proof fn pci_claim_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, bus: usize, device: usize, function: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        domains_disjoint(u1, a, b),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures pci_claim_syscall_result(u1, cpu_id, bus, device, function) == pci_claim_syscall_result(u2, cpu_id, bus, device, function),
{
    let cpu = u1.cpu_arr[cpu_id as int];
    let p = cpu.current_prc->Some_0;
    let c = u1.prc_mp[p].owning_ctn;
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(p) && v1.processes[p] == v2.processes[p]
        &&& v1.containers.dom().contains(c) && v1.containers[c] == v2.containers[c]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf); };
    if u1.ctn_mp[c].parent is None {
        reveal(kernel_u_container_root_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
        if c == b {
            assert(u1.ctn_mp[c].subtree_set.contains(a));
        } else {
            assert(u1.ctn_mp[c].subtree_set.contains(b));
            assert(u1.ctn_mp[b].uppertree_seq.contains(c));
            assert(u1.ctn_mp[c].uppertree_seq.contains(b));
        }
    }
}
} // verus!
