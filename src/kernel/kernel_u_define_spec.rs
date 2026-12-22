use vstd::prelude::*;
use crate::*;

verus! {
    pub open spec fn pagetable_map_to_u(pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap) -> Map<RwLockPageTableRoot, PageTableU> {
        Map::new(pt_mp.dom(), |pt: RwLockPageTableRoot| whole_pagetable(pt_mp, pt_lower, pt).to_u(pt_mp.spec_index(pt).lock_state_u()))
    }

    pub open spec fn iommu_table_map_to_u(it_mp: IommuTableLockedMap) -> Map<RwLockPageTableRoot, PageTableU> {
        Map::new(it_mp.dom(), |it: RwLockPageTableRoot| it_mp.spec_index(it).view().to_u(it_mp.spec_index(it).lock_state_u()))
    }

    /// What cpu `key.0` may still use under PCID `key.1`: what it caches there, except under a user PCID other than its current one
    /// that is marked for a flush at its next activation, where it may use nothing.
    pub open spec fn cpu_tlb_usable(krnl: KernelK, key: (CpuId, Pcid)) -> SingleTLB {
        if index_valid(NUM_CPUS, key.0) && pcid_valid(key.1) && key.1 != KERNEL_DEFAULT_PCID && krnl.pcid_needflush.spec_index(key.0, key.1).view().needflush
            && krnl.cpu_arr.spec_index(key.0).view().view().view().current_pcid != key.1 {
            SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }
        } else { krnl.cpu_tlb.view().spec_index(key) }
    }

    /// The TLBs of `krnl` as the user projection shows them: per cpu and PCID, what the cpu may still use.
    pub open spec fn cpu_tlb_to_u(krnl: KernelK) -> Map<(CpuId, Pcid), SingleTLB> { Map::new(krnl.cpu_tlb.view().dom(), |key: (CpuId, Pcid)| cpu_tlb_usable(krnl, key)) }

    /// Kernel projection sampled at atomic-section boundaries. Object lock modes
    /// and the cpus holding each lock are visible; ownership tokens and allocator internals are not.
    pub ghost struct KernelU{
        pub cpu_arr: Seq<CpuU>,
        pub ctn_mp: Map<RwLockContainerPtr, ContainerU>,
        pub prc_mp: Map<RwLockProcessPtr, ProcessU>,
        pub thrd_mp: Map<RwLockThreadPtr, ThreadU>,
        pub edp_mp: Map<RwLockEndpointPtr, EndpointU>,
        pub iommu_root_table: IommuRootTableU,
        /// Per cpu and PCID, the translations the cpu may still use (`cpu_tlb_usable`).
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
    /// frame otherwise; any other thread's are its saved trap frame. A thread that uses the extended registers shows as `fp` its
    /// cpu's content while RUNNING (the kernel never touches it) and its save area's otherwise; a killed or zombie thread shows none.
    pub open spec fn kernel_k_to_kernel_u_unfolded(krnl: KernelK) -> KernelU {
        KernelU {
            iommu_root_table: krnl.irt.view().to_u(), cpu_tlb: cpu_tlb_to_u(krnl), iommu_tlb: krnl.iommu_tlb.view(), kernel_l4_end: krnl.dflt_pt.view().kernel_l4_end,
            pci_bars: krnl.pci_bars.view(),
            edp_mp: Map::new(krnl.edp_mp.dom(), |e: RwLockEndpointPtr| {
                let endpoint = krnl.edp_mp.spec_index(e);
                EndpointU {
                    lock_state: endpoint.lock_state_u(),
                    queue: endpoint.view().queue.view(), queue_state: endpoint.view().queue_state,
                    owning_thrds: endpoint.view().owning_thrds.view(), owning_ctn: endpoint.view().owning_ctn,
                    being_killed: endpoint.being_killed(),
                }
            }),
            cpu_arr: Seq::new(NUM_CPUS as nat, |i: int| {
                let cpu = krnl.cpu_arr.spec_index(i as usize).value.view().view();
                CpuU {
                    lock_state: krnl.cpu_arr.spec_index(i as usize).value.lock_state_u(),
                    owning_ctn: cpu.owning_ctn, state: cpu.state, current_prc: cpu.current_prc, current_thrd: cpu.current_thrd,
                    being_killed: krnl.cpu_arr.spec_index(i as usize).value.being_killed(),
                    op: krnl.cpu_op.view().view().spec_index(i),
                }
            }),
            ctn_mp: Map::new(krnl.ctn_mp.dom(), |c: RwLockContainerPtr| {
                let container = krnl.ctn_mp.spec_index(c).view();
                let container_ghost = krnl.ctn_mp.spec_index(c).view_ghost();
                let container_ro = krnl.ctn_mp.spec_index(c).view_rodata().view();
                ContainerU {
                    lock_state: krnl.ctn_mp.spec_index(c).lock_state_u(),
                    write_owner: krnl.ctn_mp.spec_index(c).write_owner_u(), zombie: container.zombie,
                    children: container.children.view(), uppertree_seq: container.uppertree_seq.view(), subtree_set: container_ghost.subtree_set.view(),
                    root_prc: container.root_prc, owned_prcs: container_ghost.owned_prcs.view(), owned_thrds: container_ghost.owned_thrds.view(),
                    owned_edps: container_ghost.owned_edps.view(), owned_pgs: container.owned_pgs.view(),
                    parent: container_ro.parent, depth: container_ro.depth, cpu_set: container_ro.cpu_set,
                    cpu_set_lock: krnl.cpu_set_mp.spec_index(container_ro.cpu_set).lock_state_u(),
                    cpu_offline_requests: cpu_offline_requests_of(krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))),
                    run_queues: scheduler_shards_of(krnl.sched_mp.spec_index(container_ro.sched_ptr)),
                    free_pcids: krnl.pcid_allc_mp.spec_index(container_ro.pcid_allc_ptr).view().free_stack.view(),
                    quota_4k: krnl.allc_4k_mp.spec_index(container_ro.allc_ptr_4k).quota.view().view(),
                    quota_2m: krnl.allc_2m_mp.spec_index(container_ro.allc_ptr_2m).quota.view().view(),
                    quota_1g: krnl.allc_1g_mp.spec_index(container_ro.allc_ptr_1g).quota.view().view(),
                    being_killed: krnl.ctn_mp.spec_index(c).being_killed(),
                    cpu_set_killed: krnl.cpu_set_mp.spec_index(container_ro.cpu_set).being_killed(),
                }
            }),
            prc_mp: Map::new(krnl.prc_mp.dom(), |p: RwLockProcessPtr| {
                let process = krnl.prc_mp.spec_index(p).view();
                let process_ghost = krnl.prc_mp.spec_index(p).view_ghost();
                let process_ro = krnl.prc_mp.spec_index(p).view_rodata().view();
                ProcessU {
                    lock_state: krnl.prc_mp.spec_index(p).lock_state_u(),
                    zombie: process.zombie,
                    pt: if process.zombie { None } else {
                        let pt = pagetable_map_to_u(krnl.pt_mp, krnl.pt_lower.view()).spec_index(process.pt_ptr);
                        Some(pt)
                    },
                    it: match (process.zombie, process.it_ptr) {
                        (false, Some(it_ptr)) => {
                            let it = iommu_table_map_to_u(krnl.it_mp).spec_index(it_ptr);
                            Some(it)
                        },
                        _ => None,
                    },
                    pcid: process_ro.pcid, owning_ctn: process_ro.owning_ctn,
                    quota_4k: process.quota_4k, quota_2m: process.quota_2m, quota_1g: process.quota_1g, parent: process_ro.parent, children: process.children.view(), depth: process_ro.depth,
                    uppertree_seq: process.uppertree_seq.view(), subtree_set: process_ghost.subtree_set.view(), owned_thrds: process.owned_thrds.view(),
                    being_killed: krnl.prc_mp.spec_index(p).being_killed(),
                }
            }),
            thrd_mp: Map::new(krnl.thrd_mp.dom(), |t: RwLockThreadPtr| {
                let thread = krnl.thrd_mp.spec_index(t).view();
                ThreadU {
                    lock_state: krnl.thrd_mp.spec_index(t).lock_state_u(),
                    state: thread.state, caller: thread.caller, callee: thread.callee, owning_ctn: thread.owning_ctn, owning_prc: thread.owning_prc, last_cpu: thread.last_cpu,
                    quota_4k: thread.quota_4k, quota_2m: thread.quota_2m, quota_1g: thread.quota_1g, edp_descriptors: thread.edp_descriptors.view(),
                    blocking_edp_ptr: thread.blocking_edp_ptr, ipc_payload: thread.ipc_payload, pager_edp_idx: thread.pager_edp_idx, pending_ret: thread.pending_ret,
                    regs: match thread.state {
                        ThreadState::RUNNING { cpu_id } => if krnl.cpu_op.view().view().spec_index(cpu_id as int) is User { krnl.cpu_regs.view().view().spec_index(cpu_id as int) }
                            else { krnl.cpu_trap_frame.view().view().spec_index(cpu_id).value() },
                        _ => thread.trap_frame.view()->Some_0,
                    },
                    fp: if thread.uses_fp && !(thread.state is KILLED) && !(thread.state is ZOMBIE) { Some(match thread.state {
                        ThreadState::RUNNING { cpu_id } => krnl.cpu_fp.view().view().spec_index(cpu_id as int),
                        _ => thread.fp_area.view(),
                    }) } else { None },
                    syscall_progress: thread.syscall_progress.view(), being_killed: krnl.thrd_mp.spec_index(t).being_killed(),
                }
            }),
        }
    }
}
