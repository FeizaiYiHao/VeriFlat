use vstd::prelude::*;
use crate::*;

verus! {
/// The projected map domains and scalar fields of the unwrapped user projection, without unfolding any projected entry.
pub proof fn kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(krnl: &KernelK)
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).cpu_array.len() == NUM_CPUS,
        kernel_k_to_kernel_u_unfolded(*krnl).container_map.dom() == krnl.ctn_mp.dom(),
        kernel_k_to_kernel_u_unfolded(*krnl).process_map.dom() == krnl.prc_mp.dom(),
        kernel_k_to_kernel_u_unfolded(*krnl).thread_map.dom() == krnl.thrd_mp.dom(),
        kernel_k_to_kernel_u_unfolded(*krnl).endpoint_map.dom() == krnl.ep_mp.dom(),
        kernel_k_to_kernel_u_unfolded(*krnl).iommu_root_table == krnl.irt.view().user_view(),
        kernel_k_to_kernel_u_unfolded(*krnl).cpu_tlb == krnl.cpu_tlb.view(),
        kernel_k_to_kernel_u_unfolded(*krnl).iommu_tlb == krnl.iommu_tlb.view(),
        kernel_k_to_kernel_u_unfolded(*krnl).kernel_l4_end == krnl.dflt_pt.view().kernel_l4_end,
        kernel_k_to_kernel_u_unfolded(*krnl).pci_bars == krnl.pci_bars.view(),
{}

/// One cpu slot of the unwrapped user projection, without unfolding the other projected maps.
pub proof fn kernel_cpu_user_projection_at(krnl: &KernelK, cpu_id: CpuId)
    requires index_valid(NUM_CPUS, cpu_id),
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).cpu_array.len() == NUM_CPUS,
        ({
            let c = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u_unfolded(*krnl).cpu_array[cpu_id as int] == (CpuU {
                lock_state: krnl.cpu_arr.spec_index(cpu_id).value.lock_state_u(),
                owning_container: c.owning_container, state: c.state, current_process: c.current_process, current_thread: c.current_thread,
                killed: krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: krnl.cpu_op.view().view()[cpu_id as int],
            })
        }),
{}

/// One container entry of the unwrapped user projection, without unfolding the other projected maps.
pub proof fn kernel_container_user_projection_at(krnl: &KernelK, ptr: RwLockContainerPtr)
    requires krnl.ctn_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).container_map.dom().contains(ptr),
        ({
            let c = krnl.ctn_mp.spec_index(ptr).view();
            let c_ghost = krnl.ctn_mp.spec_index(ptr).view_ghost();
            let c_ro = krnl.ctn_mp.spec_index(ptr).view_rodata().view();
            kernel_k_to_kernel_u_unfolded(*krnl).container_map[ptr] == (ContainerU {
                lock_state: krnl.ctn_mp.spec_index(ptr).lock_state_u(),
                lock_process_owner: krnl.ctn_mp.spec_index(ptr).write_owner_u(), zombie: c.zombie,
                children: c.children.view(), uppertree_seq: c.uppertree_seq.view(), subtree_set: c_ghost.subtree_set.view(),
                root_process: c.root_process, owned_processes: c_ghost.owned_processes.view(), owned_threads: c_ghost.owned_threads.view(),
                owned_endpoints: c_ghost.owned_endpoints.view(), owned_pages: c.owned_pages.view(),
                parent: c_ro.parent, depth: c_ro.depth, cpu_set: c_ro.cpu_set,
                cpu_set_lock: krnl.cpu_set_mp.spec_index(c_ro.cpu_set).lock_state_u(),
                cpu_offline_requests: cpu_offline_requests_of(krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ptr))),
                scheduler: scheduler_shards_of(krnl.sched_mp.spec_index(c_ro.scheduler)),
                free_pcids: PcidAllocator::free_pcids(krnl.pcid_allc_mp.spec_index(c_ro.pcid_allocator).view().ref_counters.view()),
                pcid_allocator_lock: krnl.pcid_allc_mp.spec_index(c_ro.pcid_allocator).lock_state_u(),
                quota_4k: krnl.allc_4k_mp.spec_index(c_ro.allocator_ptr_4k).quota.view().view(),
                quota_2m: krnl.allc_2m_mp.spec_index(c_ro.allocator_ptr_2m).quota.view().view(),
                quota_1g: krnl.allc_1g_mp.spec_index(c_ro.allocator_ptr_1g).quota.view().view(),
                killed: krnl.ctn_mp.spec_index(ptr).being_killed(),
                cpu_set_killed: krnl.cpu_set_mp.spec_index(c_ro.cpu_set).being_killed(),
            })
        }),
{}

/// One process entry of the unwrapped user projection, without unfolding the other projected maps.
pub proof fn kernel_process_user_projection_at(krnl: &KernelK, ptr: RwLockProcessPtr)
    requires krnl.prc_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).process_map.dom().contains(ptr),
        ({
            let p = krnl.prc_mp.spec_index(ptr).view();
            let p_ghost = krnl.prc_mp.spec_index(ptr).view_ghost();
            let p_ro = krnl.prc_mp.spec_index(ptr).view_rodata().view();
            kernel_k_to_kernel_u_unfolded(*krnl).process_map[ptr] == (ProcessU {
                lock_state: krnl.prc_mp.spec_index(ptr).lock_state_u(), zombie: p.zombie,
                pagetable: if p.zombie { None } else {
                    let t = pagetable_map_to_u(krnl.pt_mp, krnl.pt_lower.view()).spec_index(p.pagetable);
                    Some(t)
                },
                iommu_table: match (p.zombie, p.iommu_table) {
                    (false, Some(iommu_table)) => {
                        let t = iommu_table_map_to_u(krnl.it_mp).spec_index(iommu_table);
                        Some(t)
                    },
                    _ => None,
                },
                pcid: p_ro.pcid, owning_container: p_ro.owning_container, quota_4k: p.quota_4k, quota_2m: p.quota_2m, quota_1g: p.quota_1g,
                parent: p_ro.parent, children: p.children.view(), depth: p_ro.depth, uppertree_seq: p.uppertree_seq.view(),
                subtree_set: p_ghost.subtree_set.view(), owned_threads: p.owned_threads.view(), killed: krnl.prc_mp.spec_index(ptr).being_killed(),
            })
        }),
{}

/// One thread entry of the unwrapped user projection, without unfolding the other projected maps.
pub proof fn kernel_thread_user_projection_at(krnl: &KernelK, ptr: RwLockThreadPtr)
    requires krnl.thrd_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).thread_map.dom().contains(ptr),
        ({
            let thread = krnl.thrd_mp.spec_index(ptr);
            let t = thread.view();
            kernel_k_to_kernel_u_unfolded(*krnl).thread_map[ptr] == (ThreadU {
                lock_state: thread.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_container: t.owning_container, owning_proc: t.owning_proc, last_cpu: t.last_cpu,
                quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                endpoint_descriptors: t.endpoint_descriptors.view(), blocking_endpoint_ptr: t.blocking_endpoint_ptr,
                ipc_payload: t.ipc_payload, pager_endpoint_index: t.pager_endpoint_index, error_code: t.error_code,
                regs: match t.state { ThreadState::RUNNING { cpu_id } => if krnl.cpu_op.view().view()[cpu_id as int] is User { krnl.cpu_regs.view().view()[cpu_id as int] } else { krnl.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                syscall_progress: t.syscall_progress.view(), killed: thread.being_killed(),
            })
        }),
{}

/// One endpoint entry of the unwrapped user projection, without unfolding the other projected maps.
pub proof fn kernel_endpoint_user_projection_at(krnl: &KernelK, ptr: RwLockEndpointPtr)
    requires krnl.ep_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u_unfolded(*krnl).endpoint_map.dom().contains(ptr),
        ({
            let e = krnl.ep_mp.spec_index(ptr);
            kernel_k_to_kernel_u_unfolded(*krnl).endpoint_map[ptr] == (EndpointU {
                lock_state: e.lock_state_u(), queue: e.view().queue.view(), queue_state: e.view().queue_state,
                owning_threads: e.view().owning_threads.view(), owning_container: e.view().owning_container, killed: e.being_killed(),
            })
        }),
{}

} // verus!
