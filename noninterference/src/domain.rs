use vstd::prelude::*;
use crate::*;

verus! {
/// Container `c` lies in the container subtree rooted at `root`.
pub open spec fn in_domain(u: KernelU, root: RwLockContainerPtr, c: RwLockContainerPtr) -> bool {
    c == root || u.ctn_mp[root].subtree_set.contains(c)
}

/// What the domain rooted at `root` observes, including lock modes: its containers; every process,
/// thread, and endpoint one of its containers owns; whether DMA translation is attached for each PCI
/// function in its processes' page-table function arrays; every endpoint its threads hold, per descriptor; its cpus; the first
/// kernel L4 index, which bounds every user range; and the public BAR table, fixed at boot.
#[verifier::ext_equal]
pub ghost struct DomainView {
    pub containers: Map<RwLockContainerPtr, ContainerU>,
    pub processes: Map<RwLockProcessPtr, ProcessU>,
    pub pci_attached: Map<RwLockProcessPtr, Map<PciBdf, bool>>,
    pub threads: Map<RwLockThreadPtr, ThreadU>,
    pub endpoints: Map<RwLockEndpointPtr, EndpointU>,
    pub held_endpoints: Map<RwLockThreadPtr, Seq<Option<EndpointU>>>,
    pub cpus: Seq<Option<CpuU>>,
    pub kernel_l4_end: usize,
    pub pci_bars: Seq<PciBarEntry>,
}

/// The PCI functions in the page-table function array of `process`; a zombie, which has no page table, holds none.
pub open spec fn process_pci_functions(process: ProcessU) -> Set<PciBdf> {
    if process.pt is Some { process.pt->Some_0.pci_functions.dom() } else { Set::empty() }
}

pub open spec fn domain_view(u: KernelU, root: RwLockContainerPtr) -> DomainView {
    let threads = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| in_domain(u, root, u.thrd_mp[t].owning_ctn));
    let processes = u.prc_mp.dom().filter(|p: RwLockProcessPtr| in_domain(u, root, u.prc_mp[p].owning_ctn));
    DomainView {
        containers: Map::new(u.ctn_mp.dom().filter(|c: RwLockContainerPtr| in_domain(u, root, c)), |c: RwLockContainerPtr| u.ctn_mp[c]),
        processes: Map::new(processes, |p: RwLockProcessPtr| u.prc_mp[p]),
        pci_attached: Map::new(processes, |p: RwLockProcessPtr|
            Map::new(process_pci_functions(u.prc_mp[p]), |bdf: PciBdf| u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int])),
        threads: Map::new(threads, |t: RwLockThreadPtr| u.thrd_mp[t]),
        endpoints: Map::new(u.edp_mp.dom().filter(|e: RwLockEndpointPtr| in_domain(u, root, u.edp_mp[e].owning_ctn)),
            |e: RwLockEndpointPtr| u.edp_mp[e]),
        held_endpoints: Map::new(threads, |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| match u.thrd_mp[t].edp_descriptors[i] { Some(e) => Some(u.edp_mp[e]), None => None })),
        cpus: Seq::new(NUM_CPUS as nat, |i: int| if in_domain(u, root, u.cpu_arr[i].owning_ctn) { Some(u.cpu_arr[i]) } else { None }),
        kernel_l4_end: u.kernel_l4_end,
        pci_bars: u.pci_bars,
    }
}

/// The cpu `cpu_id` belongs to the domain rooted at `root`, so its steps are steps of that domain.
pub open spec fn steps_in_domain(u: KernelU, cpu_id: CpuId, root: RwLockContainerPtr) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& in_domain(u, root, u.cpu_arr[cpu_id as int].owning_ctn)
}
} // verus!
