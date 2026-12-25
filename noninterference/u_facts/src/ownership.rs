use vstd::prelude::*;
use veriflat_kernel_core::*;

verus! {
/// Container-tree domain closure, subtree/uppertree duality, ancestor transitivity, a parent being an
/// ancestor, and a child naming its parent.
#[verifier::opaque]
pub open spec fn kernel_u_container_tree_wf(u: KernelU) -> bool {
    &&& forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].subtree_set.contains(d)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].subtree_set.contains(d) ==> u.ctn_mp.dom().contains(d)
    &&& forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].uppertree_seq.contains(d)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].uppertree_seq.contains(d) ==> u.ctn_mp.dom().contains(d)
    &&& forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].subtree_set.contains(d)] #![trigger u.ctn_mp[d].uppertree_seq.contains(c)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(d) ==> u.ctn_mp[c].subtree_set.contains(d) == u.ctn_mp[d].uppertree_seq.contains(c)
    &&& forall|c: RwLockContainerPtr, d: RwLockContainerPtr, e: RwLockContainerPtr|
        #![trigger u.ctn_mp[e].uppertree_seq.contains(d), u.ctn_mp[d].uppertree_seq.contains(c)]
        u.ctn_mp.dom().contains(e) && u.ctn_mp[e].uppertree_seq.contains(d) && u.ctn_mp[d].uppertree_seq.contains(c)
        ==> u.ctn_mp[e].uppertree_seq.contains(c)
    &&& forall|c: RwLockContainerPtr| #![trigger u.ctn_mp[c].parent] u.ctn_mp.dom().contains(c) && u.ctn_mp[c].parent is Some
        ==> u.ctn_mp.dom().contains(u.ctn_mp[c].parent->Some_0) && u.ctn_mp[c].uppertree_seq.contains(u.ctn_mp[c].parent->Some_0)
    &&& forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].children.contains(d)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].children.contains(d) ==> u.ctn_mp.dom().contains(d) && u.ctn_mp[d].parent == Some(c)
}

/// Process-container membership and same-container process ancestry.
#[verifier::opaque]
pub open spec fn kernel_u_process_ownership_wf(u: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger u.prc_mp.dom().contains(p)] u.prc_mp.dom().contains(p) ==> {
        &&& u.ctn_mp.dom().contains(u.prc_mp[p].owning_ctn)
        &&& u.ctn_mp[u.prc_mp[p].owning_ctn].owned_prcs.contains(p)
    }
    &&& forall|c: RwLockContainerPtr, p: RwLockProcessPtr| #![trigger u.ctn_mp[c].owned_prcs.contains(p)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].owned_prcs.contains(p) ==> u.prc_mp.dom().contains(p) && u.prc_mp[p].owning_ctn == c
    &&& forall|p: RwLockProcessPtr, q: RwLockProcessPtr| #![trigger u.prc_mp[p].uppertree_seq.contains(q)]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].uppertree_seq.contains(q)
        ==> u.prc_mp.dom().contains(q) && u.prc_mp[q].owning_ctn == u.prc_mp[p].owning_ctn
}

/// Thread-process-container membership and scheduler membership. A killed or dangling thread may have left its process,
/// which may already be gone.
#[verifier::opaque]
pub open spec fn kernel_u_thread_ownership_wf(u: KernelU) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp.dom().contains(t)] u.thrd_mp.dom().contains(t) ==> {
        &&& u.ctn_mp.dom().contains(u.thrd_mp[t].owning_ctn)
        &&& u.ctn_mp[u.thrd_mp[t].owning_ctn].owned_thrds.contains(t)
        &&& u.thrd_mp[t].blocking_edp_ptr is Some ==> u.thrd_mp[t].state.is_endpoint_waiting()
    }
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp.dom().contains(t)]
        u.thrd_mp.dom().contains(t) && !(u.thrd_mp[t].state is KILLED) && !(u.thrd_mp[t].state is DANGLING) ==> {
        &&& u.prc_mp.dom().contains(u.thrd_mp[t].owning_prc)
        &&& u.prc_mp[u.thrd_mp[t].owning_prc].owning_ctn == u.thrd_mp[t].owning_ctn
        &&& u.prc_mp[u.thrd_mp[t].owning_prc].owned_thrds.contains(t)
    }
    &&& forall|c: RwLockContainerPtr, t: RwLockThreadPtr| #![trigger u.ctn_mp[c].owned_thrds.contains(t)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].owned_thrds.contains(t) ==> u.thrd_mp.dom().contains(t) && u.thrd_mp[t].owning_ctn == c
    &&& forall|c: RwLockContainerPtr, i: CpuId, t: RwLockThreadPtr| #![trigger u.ctn_mp[c].run_queues[i as int].contains(t)]
        u.ctn_mp.dom().contains(c) && index_valid(NUM_CPUS, i) && u.ctn_mp[c].run_queues[i as int].contains(t)
            ==> u.thrd_mp.dom().contains(t) && u.thrd_mp[t].owning_ctn == c
}

/// Endpoint-container membership, descriptor references, and queue membership.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_ownership_wf(u: KernelU) -> bool {
    &&& forall|e: RwLockEndpointPtr| #![trigger u.edp_mp.dom().contains(e)] u.edp_mp.dom().contains(e) ==> {
        &&& u.ctn_mp.dom().contains(u.edp_mp[e].owning_ctn)
        &&& u.ctn_mp[u.edp_mp[e].owning_ctn].owned_edps.contains(e)
    }
    &&& forall|c: RwLockContainerPtr, e: RwLockEndpointPtr| #![trigger u.ctn_mp[c].owned_edps.contains(e)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].owned_edps.contains(e) ==> u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_ctn == c
    &&& forall|t: RwLockThreadPtr, i: EndpointIdx| #![trigger u.thrd_mp[t].edp_descriptors[i as int]]
        u.thrd_mp.dom().contains(t) && edp_idx_valid(i) && u.thrd_mp[t].edp_descriptors[i as int] is Some ==> {
            &&& u.edp_mp.dom().contains(u.thrd_mp[t].edp_descriptors[i as int]->Some_0)
            &&& u.edp_mp[u.thrd_mp[t].edp_descriptors[i as int]->Some_0].owning_thrds.contains((t, i))
        }
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger u.edp_mp[e].owning_thrds.contains((t, i))]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((t, i))
        ==> u.thrd_mp.dom().contains(t) && edp_idx_valid(i) && u.thrd_mp[t].edp_descriptors[i as int] == Some(e)
    &&& forall|e: RwLockEndpointPtr, j: int| #![trigger u.edp_mp[e].queue[j]]
        u.edp_mp.dom().contains(e) && 0 <= j < u.edp_mp[e].queue.len() ==> u.edp_mp[e].queue.contains(u.edp_mp[e].queue[j])
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr| #![trigger u.edp_mp[e].queue.contains(t)]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].queue.contains(t)
        ==> u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state.is_endpoint_waiting() && u.thrd_mp[t].blocking_edp_ptr->Some_0 == e
}

/// Cpu ownership of its current thread and process, which is live, and the running thread of each cpu.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_ownership_wf(u: KernelU) -> bool {
    &&& u.cpu_arr.len() == NUM_CPUS
    &&& forall|i: CpuId| #![trigger u.cpu_arr[i as int]] index_valid(NUM_CPUS, i) ==> {
        &&& u.ctn_mp.dom().contains(u.cpu_arr[i as int].owning_ctn)
        &&& u.cpu_arr[i as int].current_thrd is Some ==> {
            &&& u.cpu_arr[i as int].state is Running
            &&& u.thrd_mp.dom().contains(u.cpu_arr[i as int].current_thrd->Some_0)
            &&& u.thrd_mp[u.cpu_arr[i as int].current_thrd->Some_0].owning_ctn == u.cpu_arr[i as int].owning_ctn
        }
        &&& u.cpu_arr[i as int].current_prc is Some ==> {
            &&& u.prc_mp.dom().contains(u.cpu_arr[i as int].current_prc->Some_0)
            &&& u.prc_mp[u.cpu_arr[i as int].current_prc->Some_0].owning_ctn == u.cpu_arr[i as int].owning_ctn
            &&& u.prc_mp[u.cpu_arr[i as int].current_prc->Some_0].pt is Some
        }
        &&& u.cpu_arr[i as int].state is Running ==> {
            &&& u.cpu_arr[i as int].current_thrd is Some
            &&& u.thrd_mp[u.cpu_arr[i as int].current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: i })
            &&& u.cpu_arr[i as int].current_prc == Some(u.thrd_mp[u.cpu_arr[i as int].current_thrd->Some_0].owning_prc)
        }
    }
}

/// A cpu has a current process exactly when it has a current thread.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_current_pair_wf(u: KernelU) -> bool {
    forall|i: CpuId| #![trigger u.cpu_arr[i as int]]
        index_valid(NUM_CPUS, i) ==> (u.cpu_arr[i as int].current_prc is Some) == (u.cpu_arr[i as int].current_thrd is Some)
}

/// A PCI function in a live process's page-table function array is owned by that process in the root table, and an owned
/// function sits in its owner's array unless the owner is a zombie, so no two processes hold one.
#[verifier::opaque]
pub open spec fn kernel_u_pci_ownership_wf(u: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr, bdf: PciBdf| #![trigger u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(bdf)]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(bdf)
            ==> pci_bdf_valid(bdf.0, bdf.1, bdf.2) && u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(p)
    &&& forall|b: usize, d: usize, f: usize| #![trigger u.iommu_root_table.owners[b as int][d as int][f as int]]
        pci_bdf_valid(b, d, f) && u.iommu_root_table.owners[b as int][d as int][f as int] is Some ==> {
            let p = u.iommu_root_table.owners[b as int][d as int][f as int]->Some_0;
            &&& u.prc_mp.dom().contains(p)
            &&& u.prc_mp[p].pt is Some ==> u.prc_mp[p].pt->Some_0.pci_functions.dom().contains((b, d, f))
        }
}

/// Every live process's IO leaves map pages of BARs of functions in its page table's PCI function array (a 2M IO leaf maps a
/// 2M chunk of one BAR), and no RAM leaf of a page table or an IOMMU table covers a BAR page; the BAR table is well formed.
#[verifier::opaque]
pub open spec fn kernel_u_io_leaf_wf(u: KernelU) -> bool {
    &&& pci_bar_table_wf(u.pci_bars)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(va) ==> {
            let e = u.prc_mp[p].pt->Some_0.mapping_4k[va];
            &&& e.is_io ==> pci_bar_function_of_page(u.pci_bars, e.addr) is Some
                && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(pci_bar_function_of_page(u.pci_bars, e.addr)->0)
            &&& !e.is_io ==> page_ptr_valid(e.addr) && !pci_bar_page(u.pci_bars, e.addr)
        }
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_2m[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_2m.dom().contains(va) ==> {
            let e = u.prc_mp[p].pt->Some_0.mapping_2m[va];
            &&& e.is_io ==> pci_bar_function_of_page(u.pci_bars, e.addr) is Some && pci_bar_2m_page(u.pci_bars, e.addr)
                && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(pci_bar_function_of_page(u.pci_bars, e.addr)->0)
            &&& !e.is_io ==> page_ptr_2m_valid(e.addr) && forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x200000 ==> !pci_bar_page(u.pci_bars, q)
        }
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_1g[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_1g.dom().contains(va) ==> {
            let e = u.prc_mp[p].pt->Some_0.mapping_1g[va];
            &&& page_ptr_1g_valid(e.addr)
            &&& forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x4000_0000 ==> !pci_bar_page(u.pci_bars, q)
        }
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].it->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].it is Some && u.prc_mp[p].it->Some_0.mapping_4k.dom().contains(va) ==> {
            let e = u.prc_mp[p].it->Some_0.mapping_4k[va];
            &&& page_ptr_valid(e.addr)
            &&& !pci_bar_page(u.pci_bars, e.addr)
        }
}

/// A container without a parent has every other container in its subtree: it is the root of the container tree.
#[verifier::opaque]
pub open spec fn kernel_u_container_root_wf(u: KernelU) -> bool {
    forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].parent, u.ctn_mp[c].subtree_set.contains(d)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(d) && u.ctn_mp[c].parent is None && c != d ==> u.ctn_mp[c].subtree_set.contains(d)
}

/// Every ancestor of a container is shallower than it, so no container is its own ancestor.
#[verifier::opaque]
pub open spec fn kernel_u_container_depth_wf(u: KernelU) -> bool {
    forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].uppertree_seq.contains(d)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].uppertree_seq.contains(d) ==> u.ctn_mp[d].depth < u.ctn_mp[c].depth
}

/// A container that owns processes owns its root process.
#[verifier::opaque]
pub open spec fn kernel_u_container_root_process_wf(u: KernelU) -> bool {
    forall|c: RwLockContainerPtr| #![trigger u.ctn_mp[c].root_prc]
        u.ctn_mp.dom().contains(c) && !u.ctn_mp[c].owned_prcs.is_empty() ==> u.ctn_mp[c].owned_prcs.contains(u.ctn_mp[c].root_prc)
}

/// A child of a process belongs to the process's container.
#[verifier::opaque]
pub open spec fn kernel_u_process_children_wf(u: KernelU) -> bool {
    forall|p: RwLockProcessPtr, c: RwLockProcessPtr| #![trigger u.prc_mp[p].children.contains(c)]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].children.contains(c) ==> u.prc_mp.dom().contains(c) && u.prc_mp[c].owning_ctn == u.prc_mp[p].owning_ctn
}

/// A thread a process owns belongs to the process's container.
#[verifier::opaque]
pub open spec fn kernel_u_process_threads_wf(u: KernelU) -> bool {
    forall|p: RwLockProcessPtr, t: RwLockThreadPtr| #![trigger u.prc_mp[p].owned_thrds.contains(t)]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].owned_thrds.contains(t) ==> u.thrd_mp.dom().contains(t) && u.thrd_mp[t].owning_ctn == u.prc_mp[p].owning_ctn
}

/// A running thread is the current thread of the cpu its state names.
#[verifier::opaque]
pub open spec fn kernel_u_running_thread_cpu_wf(u: KernelU) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].state] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING
        ==> index_valid(NUM_CPUS, u.thrd_mp[t].state->RUNNING_cpu_id) && u.cpu_arr[u.thrd_mp[t].state->RUNNING_cpu_id as int].current_thrd == Some(t)
}

/// A thread waiting on an endpoint waits in that endpoint's queue.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_wait_wf(u: KernelU) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].blocking_edp_ptr]
        u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state.is_endpoint_waiting() && u.thrd_mp[t].blocking_edp_ptr is Some
        ==> u.edp_mp.dom().contains(u.thrd_mp[t].blocking_edp_ptr->Some_0) && u.edp_mp[u.thrd_mp[t].blocking_edp_ptr->Some_0].queue.contains(t)
}

/// Every endpoint has a holder, and a held endpoint belongs to its holder's container or to an ancestor of it.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_holder_wf(u: KernelU) -> bool {
    &&& forall|e: RwLockEndpointPtr| #![trigger u.edp_mp[e].owning_thrds] u.edp_mp.dom().contains(e) ==> u.edp_mp[e].owning_thrds.len() != 0
    &&& forall|t: RwLockThreadPtr, i: EndpointIdx| #![trigger u.thrd_mp[t].edp_descriptors[i as int]]
        u.thrd_mp.dom().contains(t) && edp_idx_valid(i) && u.thrd_mp[t].edp_descriptors[i as int] is Some ==> {
            let owner = u.edp_mp[u.thrd_mp[t].edp_descriptors[i as int]->Some_0].owning_ctn;
            owner == u.thrd_mp[t].owning_ctn || u.ctn_mp[owner].subtree_set.contains(u.thrd_mp[t].owning_ctn)
        }
}

/// A page a container owns that holds a thread or an endpoint holds one of that container's objects.
#[verifier::opaque]
pub open spec fn kernel_u_object_page_owner_wf(u: KernelU) -> bool {
    &&& forall|c: RwLockContainerPtr, t: RwLockThreadPtr| #![trigger u.ctn_mp[c].owned_pgs.contains(t), u.thrd_mp.dom().contains(t)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].owned_pgs.contains(t) && u.thrd_mp.dom().contains(t) ==> u.thrd_mp[t].owning_ctn == c
    &&& forall|c: RwLockContainerPtr, e: RwLockEndpointPtr| #![trigger u.ctn_mp[c].owned_pgs.contains(e), u.edp_mp.dom().contains(e)]
        u.ctn_mp.dom().contains(c) && u.ctn_mp[c].owned_pgs.contains(e) && u.edp_mp.dom().contains(e) ==> u.edp_mp[e].owning_ctn == c
}

/// A thread and the caller it serves share a container, and that caller waits for its reply or dangles; a thread has a
/// callee exactly while it waits for a reply or dangles.
#[verifier::opaque]
pub open spec fn kernel_u_thread_caller_wf(u: KernelU) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].caller] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].caller is Some ==> {
        let c = u.thrd_mp[t].caller->Some_0;
        &&& u.thrd_mp.dom().contains(c)
        &&& u.thrd_mp[c].owning_ctn == u.thrd_mp[t].owning_ctn
        &&& u.thrd_mp[c].state.is_reply_waiting()
        &&& u.thrd_mp[c].callee == Some(t)
    }
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].callee] u.thrd_mp.dom().contains(t) ==> (u.thrd_mp[t].callee is Some) == u.thrd_mp[t].state.is_reply_waiting()
}

/// A thread in IPC transit has a live running partner whose rendezvous names it as its peer.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_transit_wf(u: KernelU) -> bool {
    forall|d: RwLockThreadPtr| #![trigger u.thrd_mp[d].state] u.thrd_mp.dom().contains(d) && u.thrd_mp[d].state is IPC_TRANSIT ==> {
        let partner = u.thrd_mp[d].state->IPC_TRANSIT_partner;
        &&& u.thrd_mp.dom().contains(partner)
        &&& u.thrd_mp[partner].state is RUNNING
        &&& progress_peer_of(u.thrd_mp[partner].syscall_progress) == Some(d)
    }
}

/// A thread inside a syscall is running and write-held by the cpu it runs on: only a running thread records syscall progress,
/// under its own cpu's write hold.
#[verifier::opaque]
pub open spec fn kernel_u_progress_only_running_wf(u: KernelU) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].syscall_progress is Some
        ==> u.thrd_mp[t].state is RUNNING && u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: u.thrd_mp[t].state->RUNNING_cpu_id })
}

/// A cpu inside a syscall that write-holds its own container holds it under a recorded owner.
#[verifier::opaque]
pub open spec fn kernel_u_own_container_owner_wf(u: KernelU) -> bool {
    forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x)
        && u.cpu_arr[x as int].lock_state == (LockStateU::WriteLocked { writer: x })
        && u.ctn_mp.dom().contains(u.cpu_arr[x as int].owning_ctn)
        && u.ctn_mp[u.cpu_arr[x as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        ==> u.ctn_mp[u.cpu_arr[x as int].owning_ctn].write_owner is Some
}

/// A zombie thread waits for the killer that reclaims it: its container is marked when its process is the container's root
/// process, of depth 0, and its process is marked otherwise.
#[verifier::opaque]
pub open spec fn kernel_u_thread_zombie_wf(u: KernelU) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].state] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is ZOMBIE
        ==> if u.prc_mp[u.thrd_mp[t].owning_prc].depth == 0 { u.ctn_mp[u.thrd_mp[t].owning_ctn].being_killed }
            else { u.prc_mp[u.thrd_mp[t].owning_prc].being_killed }
}

/// Every container's 4K quota is a summand of its allocator's conservation law, so it stays below `usize::MAX`.
#[verifier::opaque]
pub open spec fn kernel_u_container_quota_room_wf(u: KernelU) -> bool {
    forall|c: RwLockContainerPtr| #![trigger u.ctn_mp[c].quota_4k] u.ctn_mp.dom().contains(c) ==> u.ctn_mp[c].quota_4k < usize::MAX
}

/// Every process's 4K quota is below `usize::MAX`: it is at most the free pages of its container's 4K allocator, which are fewer.
#[verifier::opaque]
pub open spec fn kernel_u_process_quota_room_wf(u: KernelU) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].quota_4k] u.prc_mp.dom().contains(p) ==> u.prc_mp[p].quota_4k < usize::MAX
}

/// A process's depth counts its distinct live ancestors, which are fewer than the pages, so a child's depth fits a `usize`.
#[verifier::opaque]
pub open spec fn kernel_u_process_depth_room_wf(u: KernelU) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].depth] u.prc_mp.dom().contains(p) ==> u.prc_mp[p].depth < usize::MAX
}

/// Every thread's recorded IPC payload is well formed; a Pages payload names a well-formed range.
#[verifier::opaque]
pub open spec fn kernel_u_ipc_payload_wf(u: KernelU) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t].ipc_payload] u.thrd_mp.dom().contains(t) ==> u.thrd_mp[t].ipc_payload.wf()
}

/// A thread waiting in an endpoint's queue holds a descriptor of that endpoint.
#[verifier::opaque]
pub open spec fn kernel_u_endpoint_waiter_holds_wf(u: KernelU) -> bool {
    forall|e: RwLockEndpointPtr, t: RwLockThreadPtr| #![trigger u.edp_mp[e].queue.contains(t)]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].queue.contains(t) ==> u.thrd_mp[t].edp_descriptors.contains(Some(e))
}

/// Ownership, reference, and tree facts that hold in the user projection of every well-formed kernel.
pub open spec fn kernel_u_ownership_wf(u: KernelU) -> bool {
    &&& kernel_u_container_tree_wf(u)
    &&& kernel_u_process_ownership_wf(u)
    &&& kernel_u_thread_ownership_wf(u)
    &&& kernel_u_endpoint_ownership_wf(u)
    &&& kernel_u_cpu_ownership_wf(u)
    &&& kernel_u_pci_ownership_wf(u)
    &&& kernel_u_container_depth_wf(u)
    &&& kernel_u_container_root_process_wf(u)
    &&& kernel_u_process_children_wf(u)
    &&& kernel_u_process_threads_wf(u)
    &&& kernel_u_running_thread_cpu_wf(u)
    &&& kernel_u_endpoint_wait_wf(u)
    &&& kernel_u_endpoint_holder_wf(u)
    &&& kernel_u_object_page_owner_wf(u)
    &&& kernel_u_thread_caller_wf(u)
    &&& kernel_u_ipc_transit_wf(u)
    &&& kernel_u_progress_only_running_wf(u)
    &&& kernel_u_own_container_owner_wf(u)
    &&& kernel_u_thread_zombie_wf(u)
    &&& kernel_u_io_leaf_wf(u)
    &&& kernel_u_container_root_wf(u)
    &&& kernel_u_cpu_current_pair_wf(u)
    &&& kernel_u_container_quota_room_wf(u)
    &&& kernel_u_process_quota_room_wf(u)
    &&& kernel_u_process_depth_room_wf(u)
    &&& kernel_u_ipc_payload_wf(u)
    &&& kernel_u_endpoint_waiter_holds_wf(u)
}

/// The user projection of a well-formed kernel satisfies the user-level ownership facts.
pub proof fn kernel_wf_implies_u_ownership_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_ownership_wf(kernel_k_to_kernel_u(*krnl)),
{
    reveal(kernel_k_to_kernel_u);
    assert(kernel_u_container_tree_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_container_tree_wf); reveal(container_subtree_set_wf); reveal(container_uppertree_seq_wf);
        reveal(container_root_wf); reveal(container_children_parent_wf); reveal(container_uppertree_seq_parent_wf); reveal(container_objects_wf); reveal(container_tree_fields_wf);
    };
    assert(kernel_u_process_ownership_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_process_ownership_wf); reveal(container_process_wf); reveal(container_process_tree_wf); reveal(process_uppertree_seq_wf); };
    assert(kernel_u_thread_ownership_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_thread_ownership_wf); reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf); reveal(thread_objects_wf);
        reveal(scheduler_shards_of);
    };
    assert(kernel_u_endpoint_ownership_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_endpoint_ownership_wf); reveal(container_endpoint_wf); reveal(thread_endpoint_descriptors_wf); reveal(thread_endpoint_queue_wf); };
    assert(kernel_u_cpu_ownership_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_cpu_ownership_wf); reveal(cpu_array_wf); reveal(container_cpu_wf); reveal(thread_cpu_wf); reveal(container_thread_wf); reveal(container_process_wf);
        reveal(process_cpu_wf);
    };
    assert(kernel_u_cpu_current_pair_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_cpu_current_pair_wf); reveal(cpu_array_wf); };
    assert(kernel_u_pci_ownership_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_pci_ownership_wf); reveal(IommuRootTable::to_u);
        assert forall|p: RwLockProcessPtr, bdf: PciBdf| #![trigger u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(bdf)]
            u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(bdf)
            implies pci_bdf_valid(bdf.0, bdf.1, bdf.2) && u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(p) by {
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, p);
            pci_function_ownership_wf_pagetable_at(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp, krnl.prc_mp.spec_index(p).view().pt_ptr, bdf);
        };
        assert forall|b: usize, d: usize, f: usize| #![trigger u.iommu_root_table.owners[b as int][d as int][f as int]]
            pci_bdf_valid(b, d, f) && u.iommu_root_table.owners[b as int][d as int][f as int] is Some implies {
                let p = u.iommu_root_table.owners[b as int][d as int][f as int]->Some_0;
                &&& u.prc_mp.dom().contains(p)
                &&& u.prc_mp[p].pt is Some ==> u.prc_mp[p].pt->Some_0.pci_functions.dom().contains((b, d, f))
            } by {
            pci_function_ownership_wf_function_at(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp, b, d, f);
        };
    };
    assert(kernel_u_container_depth_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_container_depth_wf); reveal(container_tree_fields_wf); reveal(container_objects_wf);
        assert forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].uppertree_seq.contains(d)]
            u.ctn_mp.dom().contains(c) && u.ctn_mp[c].uppertree_seq.contains(d) implies u.ctn_mp[d].depth < u.ctn_mp[c].depth by {
            container_uppertree_seq_wf_index_of_at(krnl.rt_ctn, krnl.ctn_mp, c, d); container_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, c, d);
        };
    };
    assert(kernel_u_container_root_process_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_container_root_process_wf); reveal(container_process_tree_wf); reveal(process_root_wf); };
    assert(kernel_u_process_children_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_process_children_wf); reveal(container_process_wf); reveal(container_process_tree_wf); reveal(process_children_parent_wf);
    };
    assert(kernel_u_process_threads_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_process_threads_wf); reveal(process_thread_wf); };
    assert(kernel_u_running_thread_cpu_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_running_thread_cpu_wf); reveal(thread_cpu_wf); reveal(cpu_array_wf); };
    assert(kernel_u_endpoint_wait_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_endpoint_wait_wf); reveal(thread_endpoint_queue_wf); };
    assert(kernel_u_endpoint_holder_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_endpoint_holder_wf); reveal(container_thread_endpoint_wf); reveal(thread_endpoint_descriptors_wf); reveal(container_endpoint_wf);
        assert forall|e: RwLockEndpointPtr| #![trigger krnl.edp_mp.dom().contains(e)] krnl.edp_mp.dom().contains(e) implies krnl.edp_mp.spec_index(e).view().owning_thrds.view().len() != 0 by {
            endpoint_objects_wf_at(krnl.edp_mp, e);
        };
    };
    assert(kernel_u_object_page_owner_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_object_page_owner_wf); reveal(container_owned_pages_wf); reveal(thread_pages_wf); reveal(endpoint_pages_wf); reveal(page_object_owner_wf);
        reveal(container_thread_wf); reveal(container_endpoint_wf); page_ptr_roundtrip(); page_ptr_valid_implies_page_index_valid();
    };
    assert(kernel_u_thread_caller_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_thread_caller_wf); reveal(thread_caller_callee_wf); reveal(thread_objects_wf); };
    assert(kernel_u_ipc_transit_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_ipc_transit_wf); reveal(thread_objects_wf); reveal(thread_ipc_transit_wf); };
    assert(kernel_u_progress_only_running_wf(kernel_k_to_kernel_u(*krnl))) by {
        reveal(kernel_u_progress_only_running_wf); reveal(thread_objects_wf); reveal(thread_syscall_progress_only_when_wlocked);
    };
    assert(kernel_u_own_container_owner_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_own_container_owner_wf);
        assert forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x)
            && u.cpu_arr[x as int].lock_state == (LockStateU::WriteLocked { writer: x })
            && u.ctn_mp.dom().contains(u.cpu_arr[x as int].owning_ctn)
            && u.ctn_mp[u.cpu_arr[x as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
            implies u.ctn_mp[u.cpu_arr[x as int].owning_ctn].write_owner is Some by { cpu_own_container_write_owner_wf_at(krnl.ctn_mp, krnl.cpu_arr, x); };
    };
    assert(kernel_u_thread_zombie_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_thread_zombie_wf); reveal(thread_zombie_wf); reveal(process_thread_wf); };
    kernel_wf_implies_u_io_leaf_wf(krnl);
    assert(kernel_u_container_root_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_container_root_wf); reveal(container_root_wf); reveal(container_uppertree_seq_wf); reveal(container_objects_wf); reveal(container_tree_fields_wf);
        assert forall|c: RwLockContainerPtr, d: RwLockContainerPtr| #![trigger u.ctn_mp[c].parent, u.ctn_mp[c].subtree_set.contains(d)]
            u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(d) && u.ctn_mp[c].parent is None && c != d implies u.ctn_mp[c].subtree_set.contains(d) by {
            let upper = krnl.ctn_mp.spec_index(d).view().uppertree_seq.view();
            let r = upper[0];
            assert(c == krnl.rt_ctn);
            assert(upper.len() > 0);
            assert(upper.contains(r));
            container_uppertree_seq_wf_index_of_at(krnl.rt_ctn, krnl.ctn_mp, d, r);
            assert(upper[krnl.ctn_mp.spec_index(r).view_rodata().view().depth as int] == r);
            assert(krnl.ctn_mp.spec_index(r).view_rodata().view().depth == 0);
        };
    };
    assert(kernel_u_container_quota_room_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_container_quota_room_wf);
        assert forall|c: RwLockContainerPtr| #![trigger u.ctn_mp[c].quota_4k] u.ctn_mp.dom().contains(c) implies u.ctn_mp[c].quota_4k < usize::MAX by {
            kernel_inv_implies_container_allocator_4k_quota_bounded(krnl, c);
        };
    };
    assert(kernel_u_process_quota_room_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_process_quota_room_wf);
        assert forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].quota_4k] u.prc_mp.dom().contains(p) implies u.prc_mp[p].quota_4k < usize::MAX by {
            let c = krnl.prc_mp.spec_index(p).view_rodata().view().owning_ctn;
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, p);
            kernel_inv_implies_container_allocator_4k_quota_bounded(krnl, c);
            container_process_quota_sums_bounded(krnl, c, p);
        };
    };
    assert(kernel_u_process_depth_room_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_process_depth_room_wf);
        assert forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].depth] u.prc_mp.dom().contains(p) implies u.prc_mp[p].depth < usize::MAX by {
            let uppers = krnl.prc_mp.spec_index(p).view().uppertree_seq.view();
            let c = krnl.prc_mp.spec_index(p).view_rodata().view().owning_ctn;
            let tree = krnl.ctn_mp.spec_index(c).view_ghost().owned_prcs.view();
            process_objects_wf_at(krnl.prc_mp, p);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, p); container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, c, p);
            container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, c); process_uppertree_seq_wf_implies_ancestors_in_dom(krnl.ctn_mp.spec_index(c).view().root_prc, tree, krnl.prc_mp, p);
            distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(krnl, uppers);
        };
    };
    assert(kernel_u_ipc_payload_wf(kernel_k_to_kernel_u(*krnl))) by { reveal(kernel_u_ipc_payload_wf); reveal(thread_objects_wf); };
    assert(kernel_u_endpoint_waiter_holds_wf(kernel_k_to_kernel_u(*krnl))) by {
        let u = kernel_k_to_kernel_u(*krnl);
        reveal(kernel_u_endpoint_waiter_holds_wf);
        assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr| #![trigger u.edp_mp[e].queue.contains(t)]
            u.edp_mp.dom().contains(e) && u.edp_mp[e].queue.contains(t) implies u.thrd_mp[t].edp_descriptors.contains(Some(e)) by {
            thread_endpoint_queue_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, e, t);
            thread_objects_wf_at(krnl.thrd_mp, t);
            let i = krnl.thrd_mp.spec_index(t).view().blocking_edp_idx.unwrap();
            assert(u.thrd_mp[t].edp_descriptors[i as int] == Some(e));
        };
    };
}

/// The page `pg_idx`, not `Unavailable`, is no BAR page.
pub proof fn page_not_unavailable_implies_not_bar_page(krnl: &KernelK, pg_idx: PageIndex)
    requires krnl.inv(), index_valid(NUM_PAGES, pg_idx), !(krnl.pg_arr.spec_index(pg_idx).view().view().state is Unavailable),
    ensures !pci_bar_page(krnl.pci_bars.view(), page_index2page_ptr(pg_idx)),
{ pci_bar_pages_unavailable_wf_at(krnl.pci_bars.view(), krnl.pg_arr, pg_idx); }

/// A BAR page is 4K aligned.
pub proof fn bar_page_implies_aligned(bars: Seq<PciBarEntry>, q: PAddr)
    requires pci_bar_page(bars, q),
    ensures q % 0x1000 == 0,
{
    let i = pci_bar_entry_of_page(bars, q)->0;
    assert(bars[i].covering_4k_pages_contain(q));
    assert(PAGE_SZ_4K == 0x1000) by (compute);
}

/// A page in the envelope of BAR entry `i` is a BAR page of entry `i`'s function.
pub proof fn bar_envelope_implies_function_of_page(bars: Seq<PciBarEntry>, i: int, p: PAddr)
    requires pci_bar_table_wf(bars), 0 <= i < bars.len(), bars[i].covering_4k_pages_contain(p),
    ensures pci_bar_page(bars, p), pci_bar_function_of_page(bars, p) == Some(bars[i].bdf),
{
    let k = pci_bar_entry_of_page(bars, p)->0;
    assert(pci_bar_entry_of_page(bars, p) is Some && bars[k].bdf == bars[i].bdf) by { pci_bar_table_wf_pair_at(bars, i, k, p); };
}

/// A 4K-aligned page inside the 2M BAR chunk at `d` is a BAR page of the chunk's function.
pub proof fn bar_chunk_page_implies_function_of_chunk(bars: Seq<PciBarEntry>, d: PAddr, p: PAddr)
    requires pci_bar_table_wf(bars), pci_bar_2m_page(bars, d), p % 0x1000 == 0, d <= p < d + 0x200000,
    ensures pci_bar_page(bars, p), pci_bar_function_of_page(bars, p) == pci_bar_function_of_page(bars, d),
{
    let e = pci_bar_entry_of_page(bars, d)->0;
    assert(bars[e].covering_4k_pages_contain(d));
    assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000) by (compute);
    assert(bars[e].covering_4k_pages_contain(p));
    bar_envelope_implies_function_of_page(bars, e, p);
}

/// The region of `count` 4K pages headed by the page `head`, which is `Mapped2m` (`count` 512) or `Mapped1g` (`count` 262144),
/// holds no BAR page.
pub proof fn mapped_huge_page_implies_no_bar_page(krnl: &KernelK, head: PageIndex, count: int, q: PAddr)
    requires
        krnl.inv(),
        index_valid(NUM_PAGES, head),
        count == 512 && krnl.pg_arr.spec_index(head).view().view().state is Mapped2m && head % 512 == 0
            || count == 262144 && krnl.pg_arr.spec_index(head).view().view().state is Mapped1g && head % 262144 == 0,
        head as int * 4096 <= q < head as int * 4096 + count * 4096,
    ensures !pci_bar_page(krnl.pci_bars.view(), q),
{
    if pci_bar_page(krnl.pci_bars.view(), q) {
        bar_page_implies_aligned(krnl.pci_bars.view(), q);
        let j = (q / 4096) as usize;
        assert(j as int * 4096 == q && head <= j < head + count) by (nonlinear_arith)
            requires q % 0x1000 == 0, head as int * 4096 <= q < head as int * 4096 + count * 4096, j == q / 4096;
        assert(NUM_PAGES == 1024 * 1024);
        assert(j < NUM_PAGES) by (nonlinear_arith) requires head < 1024 * 1024, j < head + count, count == 512 && head % 512 == 0 || count == 262144 && head % 262144 == 0;
        if j != head {
            hugepage_2m_wf_tail_forward_at(krnl.pg_arr, head, j);
            hugepage_1g_wf_tail_forward_at(krnl.pg_arr, head, j);
        }
        page_not_unavailable_implies_not_bar_page(krnl, j);
    }
}

/// The user projection of a well-formed kernel satisfies `kernel_u_io_leaf_wf`.
proof fn kernel_wf_implies_u_io_leaf_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_io_leaf_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    let bars = krnl.pci_bars.view();
    reveal(kernel_k_to_kernel_u); reveal(kernel_u_io_leaf_wf);
    page_ptr_roundtrip(); page_ptr_valid_implies_page_index_valid();
    assert forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(va) implies {
            let e = u.prc_mp[p].pt->Some_0.mapping_4k[va];
            &&& e.is_io ==> pci_bar_function_of_page(u.pci_bars, e.addr) is Some
                && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(pci_bar_function_of_page(u.pci_bars, e.addr)->0)
            &&& !e.is_io ==> page_ptr_valid(e.addr) && !pci_bar_page(u.pci_bars, e.addr)
        } by {
        let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, p);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
        krnl.default_pagetable_wf_at(pt);
        pagetable_pci_mappings_wf_present_4k_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, va);
        mapped_4k_page_pagetable_wf_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, va);
        let e = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_4k()[va];
        if !e.is_io { page_not_unavailable_implies_not_bar_page(krnl, page_ptr2page_index(e.addr)); }
    };
    assert forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_2m[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_2m.dom().contains(va) implies {
            let e = u.prc_mp[p].pt->Some_0.mapping_2m[va];
            &&& e.is_io ==> pci_bar_function_of_page(u.pci_bars, e.addr) is Some && pci_bar_2m_page(u.pci_bars, e.addr)
                && u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(pci_bar_function_of_page(u.pci_bars, e.addr)->0)
            &&& !e.is_io ==> page_ptr_2m_valid(e.addr) && forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x200000 ==> !pci_bar_page(u.pci_bars, q)
        } by {
        let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
        let c = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
        let e = c.mapping_2m()[va];
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, p);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
        krnl.default_pagetable_wf_at(pt);
        pagetable_pci_mappings_wf_present_2m_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, va);
        if e.is_io {
            let f = pci_bar_function_of_page(bars, e.addr)->0;
            pagetable_pci_mappings_wf_mapping_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, f, (va, PageSize::SZ2m));
            spec_va_2m_valid_index_roundtrip(va);
            reveal(WholePageTable::wf_mapping_2m);
            assert(c.lower.mapping_2m.spec_index(spec_index2va((spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), 0))) == e);
            c.spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
        } else {
            reveal(mapped_2m_page_pagetable_wf);
            let head = page_ptr2page_index(e.addr);
            assert(head % 512 == 0 && head as int * 4096 == e.addr) by (nonlinear_arith) requires e.addr % 0x200000 == 0, head == e.addr / 4096;
            assert forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x200000 implies !pci_bar_page(u.pci_bars, q) by {
                mapped_huge_page_implies_no_bar_page(krnl, head, 512, q);
            };
        }
    };
    assert forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_1g[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_1g.dom().contains(va) implies {
            let e = u.prc_mp[p].pt->Some_0.mapping_1g[va];
            &&& page_ptr_1g_valid(e.addr)
            &&& forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x4000_0000 ==> !pci_bar_page(u.pci_bars, q)
        } by {
        let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
        let c = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
        let e = c.mapping_1g()[va];
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, p);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
        reveal(mapped_1g_page_pagetable_wf);
        let head = page_ptr2page_index(e.addr);
        assert(head % 262144 == 0 && head as int * 4096 == e.addr) by (nonlinear_arith) requires e.addr % 0x40000000 == 0, head == e.addr / 4096;
        assert forall|q: PAddr| #![trigger pci_bar_page(u.pci_bars, q)] e.addr <= q < e.addr + 0x4000_0000 implies !pci_bar_page(u.pci_bars, q) by {
            mapped_huge_page_implies_no_bar_page(krnl, head, 262144, q);
        };
    };
    assert forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].it->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].it is Some && u.prc_mp[p].it->Some_0.mapping_4k.dom().contains(va) implies {
            let e = u.prc_mp[p].it->Some_0.mapping_4k[va];
            &&& page_ptr_valid(e.addr)
            &&& !pci_bar_page(u.pci_bars, e.addr)
        } by {
        reveal(process_iommu_table_wf); reveal(page_mappings_iommu_table_wf);
        let it = krnl.prc_mp.spec_index(p).view().it_ptr->Some_0;
        iommu_table_objects_wf_at(krnl.it_mp, it);
        let e = krnl.it_mp.spec_index(it).view().mapping_4k()[va];
        page_not_unavailable_implies_not_bar_page(krnl, page_ptr2page_index(e.addr));
    };
}
} // verus!
