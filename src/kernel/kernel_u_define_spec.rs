use vstd::prelude::*;
use crate::*;

verus! {
    pub open spec fn pagetable_map_to_u(pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap) -> Map<RwLockPageTableRoot, PageTableU> {
        Map::new(pt_mp.dom(), |pt: RwLockPageTableRoot| whole_pagetable(pt_mp, pt_lower, pt).to_u(pt_mp.spec_index(pt).lock_state_u()))
    }

    pub open spec fn iommu_table_map_to_u(it_mp: IommuTableLockedMap) -> Map<RwLockPageTableRoot, PageTableU> {
        Map::new(it_mp.dom(), |it: RwLockPageTableRoot| it_mp.spec_index(it).view().to_u(it_mp.spec_index(it).lock_state_u()))
    }

    /// Kernel projection sampled at atomic-section boundaries. Object lock modes
    /// and the cpus holding each lock are visible; ownership tokens and allocator internals are not.
    pub ghost struct KernelU{
        pub cpu_array: Seq<CpuU>,
        pub container_map: Map<RwLockContainerPtr, ContainerU>,
        pub process_map: Map<RwLockProcessPtr, ProcessU>,
        pub thread_map: Map<RwLockThreadPtr, ThreadU>,
        pub endpoint_map: Map<RwLockEndpointPtr, EndpointU>,
        pub iommu_root_table: IommuRootTableU,
        pub cpu_tlb: Map<(CpuId, Pcid), SingleTLB>,
        pub iommu_tlb: Map<VtdDomainId, SingleTLB>,
        pub kernel_l4_end: usize,
        /// The memory BARs of every PCI function; constant after boot.
        pub pci_bars: Seq<PciBarEntry>,
    }

    /// The range starts at or above the first user L4 index, compared as the implementation's prechecks do.
    pub open spec fn user_va_range(u: KernelU, range: VaRange4k) -> bool { spec_v2l4index(range.start) >= u.kernel_l4_end }

    /// Project a `KernelK` into its user-visible `KernelU`. This is the
    /// spec-level mapping used at every kernel boundary.  The boundary
    /// compares this projection with the preceding snapshot; only a changed
    /// projection is recorded as a user-visible step.
    #[verifier::opaque]
    pub open spec fn kernel_k_to_kernel_u(krnl: KernelK) -> KernelU { kernel_k_to_kernel_u_unfolded(krnl) }

    /// The body of `kernel_k_to_kernel_u`, kept separate so the wrapper can be opaque. A zombie process shows no page table
    /// and no IOMMU table. A RUNNING thread's `regs` are the CPU registers while its cpu is in user mode and the cpu's trap
    /// frame otherwise; any other thread's are its saved trap frame.
    pub open spec fn kernel_k_to_kernel_u_unfolded(krnl: KernelK) -> KernelU {
        KernelU {
            iommu_root_table: krnl.irt.view().to_u(), cpu_tlb: krnl.cpu_tlb.view(), iommu_tlb: krnl.iommu_tlb.view(), kernel_l4_end: krnl.dflt_pt.view().kernel_l4_end,
            pci_bars: krnl.pci_bars.view(),
            endpoint_map: Map::new(krnl.ep_mp.dom(), |e: RwLockEndpointPtr| {
                let endpoint = krnl.ep_mp.spec_index(e);
                EndpointU {
                    lock_state: endpoint.lock_state_u(),
                    queue: endpoint.view().queue.view(), queue_state: endpoint.view().queue_state,
                    owning_threads: endpoint.view().owning_threads.view(), owning_container: endpoint.view().owning_container,
                    killed: endpoint.being_killed(),
                }
            }),
            cpu_array: Seq::new(NUM_CPUS as nat, |i: int| {
                let cpu = krnl.cpu_arr.spec_index(i as usize).value.view().view();
                CpuU {
                    lock_state: krnl.cpu_arr.spec_index(i as usize).value.lock_state_u(),
                    owning_container: cpu.owning_container, state: cpu.state, current_process: cpu.current_process, current_thread: cpu.current_thread,
                    killed: krnl.cpu_arr.spec_index(i as usize).value.being_killed(),
                    op: krnl.cpu_op.view().view().spec_index(i),
                }
            }),
            container_map: Map::new(krnl.ctn_mp.dom(), |c: RwLockContainerPtr| {
                let container = krnl.ctn_mp.spec_index(c).view();
                let container_ghost = krnl.ctn_mp.spec_index(c).view_ghost();
                let container_ro = krnl.ctn_mp.spec_index(c).view_rodata().view();
                ContainerU {
                    lock_state: krnl.ctn_mp.spec_index(c).lock_state_u(),
                    lock_process_owner: krnl.ctn_mp.spec_index(c).write_owner_u(), zombie: container.zombie,
                    children: container.children.view(), uppertree_seq: container.uppertree_seq.view(), subtree_set: container_ghost.subtree_set.view(),
                    root_process: container.root_process, owned_processes: container_ghost.owned_processes.view(), owned_threads: container_ghost.owned_threads.view(),
                    owned_endpoints: container_ghost.owned_endpoints.view(), owned_pages: container.owned_pages.view(),
                    parent: container_ro.parent, depth: container_ro.depth, cpu_set: container_ro.cpu_set,
                    cpu_set_lock: krnl.cpu_set_mp.spec_index(container_ro.cpu_set).lock_state_u(),
                    cpu_offline_requests: cpu_offline_requests_of(krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))),
                    scheduler: scheduler_shards_of(krnl.sched_mp.spec_index(container_ro.scheduler)),
                    free_pcids: PcidAllocator::free_pcids(krnl.pcid_allc_mp.spec_index(container_ro.pcid_allocator).view().ref_counters.view()),
                    pcid_allocator_lock: krnl.pcid_allc_mp.spec_index(container_ro.pcid_allocator).lock_state_u(),
                    quota_4k: krnl.allc_4k_mp.spec_index(container_ro.allocator_ptr_4k).quota.view().view(),
                    quota_2m: krnl.allc_2m_mp.spec_index(container_ro.allocator_ptr_2m).quota.view().view(),
                    quota_1g: krnl.allc_1g_mp.spec_index(container_ro.allocator_ptr_1g).quota.view().view(),
                    killed: krnl.ctn_mp.spec_index(c).being_killed(),
                    cpu_set_killed: krnl.cpu_set_mp.spec_index(container_ro.cpu_set).being_killed(),
                }
            }),
            process_map: Map::new(krnl.prc_mp.dom(), |p: RwLockProcessPtr| {
                let process = krnl.prc_mp.spec_index(p).view();
                let process_ghost = krnl.prc_mp.spec_index(p).view_ghost();
                let process_ro = krnl.prc_mp.spec_index(p).view_rodata().view();
                ProcessU {
                    lock_state: krnl.prc_mp.spec_index(p).lock_state_u(),
                    zombie: process.zombie,
                    pagetable: if process.zombie { None } else {
                        let pt = pagetable_map_to_u(krnl.pt_mp, krnl.pt_lower.view()).spec_index(process.pagetable);
                        Some(pt)
                    },
                    iommu_table: match (process.zombie, process.iommu_table) {
                        (false, Some(it_ptr)) => {
                            let it = iommu_table_map_to_u(krnl.it_mp).spec_index(it_ptr);
                            Some(it)
                        },
                        _ => None,
                    },
                    pcid: process_ro.pcid, owning_container: process_ro.owning_container,
                    quota_4k: process.quota_4k, quota_2m: process.quota_2m, quota_1g: process.quota_1g, parent: process_ro.parent, children: process.children.view(), depth: process_ro.depth,
                    uppertree_seq: process.uppertree_seq.view(), subtree_set: process_ghost.subtree_set.view(), owned_threads: process.owned_threads.view(),
                    killed: krnl.prc_mp.spec_index(p).being_killed(),
                }
            }),
            thread_map: Map::new(krnl.thrd_mp.dom(), |t: RwLockThreadPtr| {
                let thread = krnl.thrd_mp.spec_index(t).view();
                ThreadU {
                    lock_state: krnl.thrd_mp.spec_index(t).lock_state_u(),
                    state: thread.state, caller: thread.caller, callee: thread.callee, owning_container: thread.owning_container, owning_proc: thread.owning_proc, last_cpu: thread.last_cpu,
                    quota_4k: thread.quota_4k, quota_2m: thread.quota_2m, quota_1g: thread.quota_1g, endpoint_descriptors: thread.endpoint_descriptors.view(),
                    blocking_endpoint_ptr: thread.blocking_endpoint_ptr, ipc_payload: thread.ipc_payload, pager_endpoint_index: thread.pager_endpoint_index, error_code: thread.error_code,
                    regs: match thread.state {
                        ThreadState::RUNNING { cpu_id } => if krnl.cpu_op.view().view().spec_index(cpu_id as int) is User { krnl.cpu_regs.view().view().spec_index(cpu_id as int) }
                            else { krnl.cpu_trap_frame.view().view().spec_index(cpu_id).value() },
                        _ => thread.trap_frame.view()->Some_0,
                    },
                    syscall_progress: thread.syscall_progress.view(), killed: krnl.thrd_mp.spec_index(t).being_killed(),
                }
            }),
        }
    }
}
