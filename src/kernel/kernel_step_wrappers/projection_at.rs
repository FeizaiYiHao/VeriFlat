use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
pub proof fn kernel_container_ancestry_projection_at(krnl: &KernelK, container: RwLockContainerPtr)
    requires krnl.ctn_mp.dom().contains(container),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(container),
        kernel_k_to_kernel_u(*krnl).ctn_mp[container].uppertree_seq == krnl.ctn_mp.spec_index(container).view().uppertree_seq.view(),
{ reveal(kernel_k_to_kernel_u); }

/// One TLB entry of the user projection: what cpu `key.0` may still use under PCID `key.1`.
pub proof fn kernel_cpu_tlb_projection_at(krnl: &KernelK, key: (CpuId, Pcid))
    requires krnl.cpu_tlb.view().dom().contains(key),
    ensures kernel_k_to_kernel_u(*krnl).cpu_tlb.dom().contains(key), kernel_k_to_kernel_u(*krnl).cpu_tlb[key] == cpu_tlb_usable(*krnl, key),
{ reveal(kernel_k_to_kernel_u); }

/// Equal TLBs, needflush bits, and current PCIDs give equal projected TLBs.
pub proof fn kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre: &KernelK, post: &KernelK)
    requires
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p)
            ==> post.pcid_needflush.spec_index(c, p).view().needflush == pre.pcid_needflush.spec_index(c, p).view().needflush,
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid,
    ensures cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post),
{ assert_maps_equal!(cpu_tlb_to_u(*pre), cpu_tlb_to_u(*post), key => {}); }

/// Equal TLBs and unchanged cpu, process, and thread non-lock fields give equal projected TLBs.
pub proof fn kernel_cpu_tlbs_and_nonlock_fields_unchanged_implies_u_cpu_tlb_eq(pre: &KernelK, post: &KernelK)
    requires post.cpu_tlb.view() == pre.cpu_tlb.view(), kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
    ensures cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post),
{
    reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}

/// The projected map domains and scalar fields of the user projection, without unfolding any projected entry.
pub proof fn kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl: &KernelK)
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr.len() == NUM_CPUS,
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom() == krnl.ctn_mp.dom(),
        kernel_k_to_kernel_u(*krnl).prc_mp.dom() == krnl.prc_mp.dom(),
        kernel_k_to_kernel_u(*krnl).thrd_mp.dom() == krnl.thrd_mp.dom(),
        kernel_k_to_kernel_u(*krnl).edp_mp.dom() == krnl.edp_mp.dom(),
        kernel_k_to_kernel_u(*krnl).iommu_root_table == krnl.irt.view().to_u(),
        kernel_k_to_kernel_u(*krnl).cpu_tlb == cpu_tlb_to_u(*krnl),
        kernel_k_to_kernel_u(*krnl).iommu_tlb == krnl.iommu_tlb.view(),
        kernel_k_to_kernel_u(*krnl).kernel_l4_end == krnl.dflt_pt.view().kernel_l4_end,
        kernel_k_to_kernel_u(*krnl).pci_bars == krnl.pci_bars.view(),
{ reveal(kernel_k_to_kernel_u); }

/// One cpu slot of the user projection, without unfolding the other projected maps.
pub proof fn kernel_cpu_projection_at(krnl: &KernelK, cpu_id: CpuId)
    requires index_valid(NUM_CPUS, cpu_id),
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr.len() == NUM_CPUS,
        ({
            let c = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int] == (CpuU {
                lock_state: krnl.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: krnl.cpu_op.view().view()[cpu_id as int],
            })
        }),
{ reveal(kernel_k_to_kernel_u); }

/// One container entry of the user projection, without unfolding the other projected maps.
pub proof fn kernel_container_projection_at(krnl: &KernelK, ptr: RwLockContainerPtr)
    requires krnl.ctn_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(ptr),
        ({
            let c = krnl.ctn_mp.spec_index(ptr).view();
            let c_ghost = krnl.ctn_mp.spec_index(ptr).view_ghost();
            let c_ro = krnl.ctn_mp.spec_index(ptr).view_rodata().view();
            kernel_k_to_kernel_u(*krnl).ctn_mp[ptr] == (ContainerU {
                lock_state: krnl.ctn_mp.spec_index(ptr).lock_state_u(), write_owner: krnl.ctn_mp.spec_index(ptr).write_owner_u(), zombie: c.zombie,
                children: c.children.view(), uppertree_seq: c.uppertree_seq.view(), subtree_set: c_ghost.subtree_set.view(),
                root_prc: c.root_prc, owned_prcs: c_ghost.owned_prcs.view(), owned_thrds: c_ghost.owned_thrds.view(),
                owned_edps: c_ghost.owned_edps.view(), owned_pgs: c.owned_pgs.view(),
                parent: c_ro.parent, depth: c_ro.depth, cpu_set: c_ro.cpu_set,
                cpu_set_lock: krnl.cpu_set_mp.spec_index(c_ro.cpu_set).lock_state_u(),
                cpu_offline_requests: cpu_offline_requests_of(krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ptr))),
                run_queues: scheduler_shards_of(krnl.sched_mp.spec_index(c_ro.sched_ptr)),
                free_pcids: krnl.pcid_allc_mp.spec_index(c_ro.pcid_allc_ptr).view().free_stack.view(),
                quota_4k: krnl.allc_4k_mp.spec_index(c_ro.allc_ptr_4k).quota.view().view(),
                quota_2m: krnl.allc_2m_mp.spec_index(c_ro.allc_ptr_2m).quota.view().view(),
                quota_1g: krnl.allc_1g_mp.spec_index(c_ro.allc_ptr_1g).quota.view().view(),
                being_killed: krnl.ctn_mp.spec_index(ptr).being_killed(),
                cpu_set_killed: krnl.cpu_set_mp.spec_index(c_ro.cpu_set).being_killed(),
            })
        }),
{ reveal(kernel_k_to_kernel_u); }

/// One process entry of the user projection, without unfolding the other projected maps.
pub proof fn kernel_process_projection_at(krnl: &KernelK, ptr: RwLockProcessPtr)
    requires krnl.prc_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(ptr),
        ({
            let p = krnl.prc_mp.spec_index(ptr).view();
            let p_ghost = krnl.prc_mp.spec_index(ptr).view_ghost();
            let p_ro = krnl.prc_mp.spec_index(ptr).view_rodata().view();
            kernel_k_to_kernel_u(*krnl).prc_mp[ptr] == (ProcessU {
                lock_state: krnl.prc_mp.spec_index(ptr).lock_state_u(), zombie: p.zombie,
                pt: if p.zombie { None } else { Some(pagetable_map_to_u(krnl.pt_mp, krnl.pt_lower.view()).spec_index(p.pt_ptr)) },
                it: match (p.zombie, p.it_ptr) {
                    (false, Some(iommu_table)) => Some(iommu_table_map_to_u(krnl.it_mp).spec_index(iommu_table)),
                    _ => None,
                },
                pcid: p_ro.pcid, owning_ctn: p_ro.owning_ctn, quota_4k: p.quota_4k, quota_2m: p.quota_2m, quota_1g: p.quota_1g,
                parent: p_ro.parent, children: p.children.view(), depth: p_ro.depth, uppertree_seq: p.uppertree_seq.view(),
                subtree_set: p_ghost.subtree_set.view(), owned_thrds: p.owned_thrds.view(), being_killed: krnl.prc_mp.spec_index(ptr).being_killed(),
            })
        }),
{ reveal(kernel_k_to_kernel_u); }

/// One B/D/F slot of the user projection's root table, without unfolding the other projected maps.
pub proof fn kernel_iommu_root_table_projection_at(krnl: &KernelK, bus: usize, device: usize, function: usize)
    requires pci_bdf_valid(bus, device, function),
    ensures kernel_k_to_kernel_u(*krnl).iommu_root_table.attached[bus as int][device as int][function as int] == (krnl.irt.view().spec_index_iommu_root(bus, device, function) is Some),
{ reveal(kernel_k_to_kernel_u); reveal(IommuRootTable::to_u); }

/// One thread entry of the user projection, without unfolding the other projected maps.
pub proof fn kernel_thread_projection_at(krnl: &KernelK, ptr: RwLockThreadPtr)
    requires krnl.thrd_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).thrd_mp.dom().contains(ptr),
        ({
            let thread = krnl.thrd_mp.spec_index(ptr);
            let t = thread.view();
            kernel_k_to_kernel_u(*krnl).thrd_mp[ptr] == (ThreadU {
                lock_state: thread.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_ctn: t.owning_ctn, owning_prc: t.owning_prc, last_cpu: t.last_cpu,
                quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                edp_descriptors: t.edp_descriptors.view(), blocking_edp_ptr: t.blocking_edp_ptr,
                ipc_payload: t.ipc_payload, pager_edp_idx: t.pager_edp_idx, pending_ret: t.pending_ret,
                regs: match t.state {
                    ThreadState::RUNNING { cpu_id } => if krnl.cpu_op.view().view()[cpu_id as int] is User { krnl.cpu_regs.view().view()[cpu_id as int] } else { krnl.cpu_trap_frame.view().view()[cpu_id].value() },
                    _ => t.trap_frame.view()->Some_0,
                },
                fp: if t.uses_fp && !(t.state is KILLED) && !(t.state is ZOMBIE) {
                    Some(match t.state { ThreadState::RUNNING { cpu_id } => krnl.cpu_fp.view().view().spec_index(cpu_id as int), _ => t.fp_area.view() })
                } else { None },
                syscall_progress: t.syscall_progress.view(), being_killed: thread.being_killed(),
            })
        }),
{ reveal(kernel_k_to_kernel_u); }

/// A thread entry that is unchanged projects to an unchanged user thread when the cpu registers, trap frames, and extended
/// registers are unchanged and, while the thread runs, its cpu stays in or out of user mode.
pub proof fn kernel_thread_unchanged_implies_u_thread_unchanged_at(pre: &KernelK, post: &KernelK, ptr: RwLockThreadPtr)
    requires
        pre.thrd_mp.dom().contains(ptr),
        post.thrd_mp.dom().contains(ptr),
        post.thrd_mp.spec_index(ptr) == pre.thrd_mp.spec_index(ptr),
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        pre.thrd_mp.spec_index(ptr).view().state matches ThreadState::RUNNING { cpu_id }
            ==> (post.cpu_op.view().view().spec_index(cpu_id as int) is User) == (pre.cpu_op.view().view().spec_index(cpu_id as int) is User),
    ensures kernel_k_to_kernel_u(*post).thrd_mp[ptr] == kernel_k_to_kernel_u(*pre).thrd_mp[ptr],
{ reveal(kernel_k_to_kernel_u); }

/// One endpoint entry of the user projection, without unfolding the other projected maps.
pub proof fn kernel_endpoint_projection_at(krnl: &KernelK, ptr: RwLockEndpointPtr)
    requires krnl.edp_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).edp_mp.dom().contains(ptr),
        ({
            let e = krnl.edp_mp.spec_index(ptr);
            kernel_k_to_kernel_u(*krnl).edp_mp[ptr] == (EndpointU {
                lock_state: e.lock_state_u(), queue: e.view().queue.view(), queue_state: e.view().queue_state,
                owning_thrds: e.view().owning_thrds.view(), owning_ctn: e.view().owning_ctn, being_killed: e.being_killed(),
            })
        }),
{ reveal(kernel_k_to_kernel_u); }

pub proof fn kernel_endpoint_queue_projection_at(krnl: &KernelK, endpoint: RwLockEndpointPtr)
    requires krnl.edp_mp.dom().contains(endpoint),
    ensures kernel_k_to_kernel_u(*krnl).edp_mp[endpoint].queue == krnl.edp_mp.spec_index(endpoint).view().queue.view(),
{ reveal(kernel_k_to_kernel_u); }

/// A cpu that `lctx` write-holds is write-locked by `lctx`'s cpu in the user view: every U step precondition that names a
/// cpu inside its syscall as its own writer reads this.
pub proof fn held_cpu_projected_writer(krnl: &KernelK, lctx: &LocalContext, cpu: CpuId)
    requires typed_lock_maps_aligned(krnl, lctx), typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu, TypedLockMode::Write),
    ensures
        krnl.cpu_arr.spec_index(cpu).value.locking_thread() is Write,
        krnl.cpu_arr.spec_index(cpu).value.locking_thread()->Write_thrd_id == lctx.cpu_id(),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() }),
{ reveal(kernel_k_to_kernel_u); reveal(LockedArray::typed_lock_map_aligned); }

pub proof fn write_held_context_implies_projected_context_write_locked(krnl: &KernelK, lctx: &LocalContext, cpu: CpuId, process: RwLockProcessPtr, thread: RwLockThreadPtr, endpoint: Option<RwLockEndpointPtr>)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), process, TypedLockMode::Write) || krnl.prc_mp.dom().contains(process),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thread, TypedLockMode::Write),
        endpoint matches Some(e) ==> krnl.edp_mp.dom().contains(e) && typed_lock_map_contains_mode(lctx.endpoint_lock_map(), e, TypedLockMode::Write),
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() }),
        typed_lock_map_contains_mode(lctx.process_lock_map(), process, TypedLockMode::Write) ==> kernel_k_to_kernel_u(*krnl).prc_mp[process].lock_state is WriteLocked,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thread].lock_state is WriteLocked,
        endpoint matches Some(e) ==> kernel_k_to_kernel_u(*krnl).edp_mp.dom().contains(e) && kernel_k_to_kernel_u(*krnl).edp_mp[e].lock_state is WriteLocked,
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(process),
        kernel_k_to_kernel_u(*krnl).thrd_mp.dom().contains(thread),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thread].owning_ctn == krnl.thrd_mp.spec_index(thread).view().owning_ctn,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thread].owning_prc == krnl.thrd_mp.spec_index(thread).view().owning_prc,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thread].syscall_progress == krnl.thrd_mp.spec_index(thread).view().syscall_progress.view(),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu as int].current_thrd == krnl.cpu_arr.spec_index(cpu).view().view().view().current_thrd,
        kernel_k_to_kernel_u(*krnl).prc_mp[process].pcid == krnl.prc_mp.spec_index(process).view_rodata().view().pcid,
        !krnl.prc_mp.spec_index(process).view().zombie && typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(process).view().pt_ptr, TypedLockMode::Write) ==> {
            &&& kernel_k_to_kernel_u(*krnl).prc_mp[process].pt is Some
            &&& kernel_k_to_kernel_u(*krnl).prc_mp[process].pt->Some_0.lock_state is WriteLocked
        },
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.thrd_mp.spec_index(thread).view().owning_ctn, TypedLockMode::Write) ==> {
            &&& kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thread).view().owning_ctn)
            &&& kernel_k_to_kernel_u(*krnl).ctn_mp[krnl.thrd_mp.spec_index(thread).view().owning_ctn].lock_state is WriteLocked
        },
        ({
            let container = krnl.thrd_mp.spec_index(thread).view().owning_ctn;
            typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write)
                && typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), krnl.ctn_mp.spec_index(container).view_rodata().view().cpu_set, TypedLockMode::Write)
                ==> kernel_k_to_kernel_u(*krnl).ctn_mp[container].cpu_set_lock is WriteLocked
        }),
        ({
            let owner = krnl.thrd_mp.spec_index(thread).view().owning_prc;
            krnl.prc_mp.dom().contains(owner) && !krnl.prc_mp.spec_index(owner).view().zombie
                && typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(owner).view().pt_ptr, TypedLockMode::Write) ==> {
                &&& kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(owner)
                &&& kernel_k_to_kernel_u(*krnl).prc_mp[owner].pt is Some
                &&& kernel_k_to_kernel_u(*krnl).prc_mp[owner].pt->Some_0.lock_state is WriteLocked
            }
        }),
        krnl.prc_mp.spec_index(process).view().it_ptr is None ==> kernel_k_to_kernel_u(*krnl).prc_mp[process].it is None,
        krnl.prc_mp.spec_index(process).view().it_ptr matches Some(t) && !krnl.prc_mp.spec_index(process).view().zombie
            && typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write) ==> {
            &&& kernel_k_to_kernel_u(*krnl).prc_mp[process].it is Some
            &&& kernel_k_to_kernel_u(*krnl).prc_mp[process].it->Some_0.lock_state is WriteLocked
        },
{
    reveal(kernel_k_to_kernel_u); reveal(LockedArray::typed_lock_map_aligned);
    held_cpu_projected_writer(krnl, lctx, cpu);
    if typed_lock_map_contains_mode(lctx.process_lock_map(), process, TypedLockMode::Write) { krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), process); }
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    if let Some(e) = endpoint { krnl.edp_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), e); }
    let pagetable = krnl.prc_mp.spec_index(process).view().pt_ptr;
    let container = krnl.thrd_mp.spec_index(thread).view().owning_ctn;
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) { krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable); }
    if typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write) { krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), container); }
    let cpu_set = krnl.ctn_mp.spec_index(container).view_rodata().view().cpu_set;
    if typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), cpu_set, TypedLockMode::Write) { krnl.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), cpu_set); }
    let owner_table = krnl.prc_mp.spec_index(krnl.thrd_mp.spec_index(thread).view().owning_prc).view().pt_ptr;
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), owner_table, TypedLockMode::Write) { krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), owner_table); }
    if let Some(t) = krnl.prc_mp.spec_index(process).view().it_ptr {
        if typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write) { krnl.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), t); }
    }
}

/// Expose concrete entries of the user projection without unfolding every projected map at the caller.
pub proof fn kernel_cpu_thread_projection_at(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_ptr: Option<RwLockEndpointPtr>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        edp_ptr is Some ==> krnl.edp_mp.dom().contains(edp_ptr->Some_0),
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr.len() == NUM_CPUS,
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom() == krnl.ctn_mp.dom(),
        kernel_k_to_kernel_u(*krnl).prc_mp.dom() == krnl.prc_mp.dom(),
        kernel_k_to_kernel_u(*krnl).thrd_mp.dom() == krnl.thrd_mp.dom(),
        kernel_k_to_kernel_u(*krnl).edp_mp.dom() == krnl.edp_mp.dom(),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let c = cpu.view().view();
            kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int] == (CpuU {
                lock_state: cpu.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: cpu.being_killed(),
                op: krnl.cpu_op.view().view()[cpu_id as int],
            })
        }),
        kernel_k_to_kernel_u(*krnl).prc_mp.spec_index(prc_ptr).lock_state == krnl.prc_mp.spec_index(prc_ptr).lock_state_u(),
        kernel_k_to_kernel_u(*krnl).prc_mp.spec_index(prc_ptr).being_killed == krnl.prc_mp.spec_index(prc_ptr).being_killed(),
        ({
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr) == (ThreadU {
                lock_state: thread.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_ctn: t.owning_ctn, owning_prc: t.owning_prc, last_cpu: t.last_cpu,
                quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                edp_descriptors: t.edp_descriptors.view(), blocking_edp_ptr: t.blocking_edp_ptr,
                ipc_payload: t.ipc_payload, pager_edp_idx: t.pager_edp_idx, pending_ret: t.pending_ret,
                regs: match t.state {
                    ThreadState::RUNNING { cpu_id } => if krnl.cpu_op.view().view()[cpu_id as int] is User { krnl.cpu_regs.view().view()[cpu_id as int] } else { krnl.cpu_trap_frame.view().view()[cpu_id].value() },
                    _ => t.trap_frame.view()->Some_0,
                },
                fp: if t.uses_fp && !(t.state is KILLED) && !(t.state is ZOMBIE) {
                    Some(match t.state { ThreadState::RUNNING { cpu_id } => krnl.cpu_fp.view().view().spec_index(cpu_id as int), _ => t.fp_area.view() })
                } else { None },
                syscall_progress: t.syscall_progress.view(), being_killed: thread.being_killed(),
            })
        }),
        edp_ptr is Some ==> {
            let e = krnl.edp_mp.spec_index(edp_ptr->Some_0);
            kernel_k_to_kernel_u(*krnl).edp_mp.spec_index(edp_ptr->Some_0) == (EndpointU {
                lock_state: e.lock_state_u(), queue: e.view().queue.view(), queue_state: e.view().queue_state,
                owning_thrds: e.view().owning_thrds.view(), owning_ctn: e.view().owning_ctn, being_killed: e.being_killed(),
            })
        },
        ({
            let c = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            krnl.ctn_mp.dom().contains(c)
                ==> kernel_k_to_kernel_u(*krnl).ctn_mp[c].free_pcids == krnl.pcid_allc_mp.spec_index(krnl.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
        }),
{ reveal(kernel_k_to_kernel_u); }

/// Every pagetable's first user L4 index is the projected user-VA bound.
pub proof fn kernel_l4_end_projection_at(krnl: &KernelK, pagetable_ptr: RwLockPageTableRoot)
    requires
        krnl.inv(),
        krnl.pt_mp.dom().contains(pagetable_ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).kernel_l4_end == whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).kernel_l4_end(),
{ reveal(kernel_k_to_kernel_u); krnl.default_pagetable_wf_at(pagetable_ptr); }

/// A live process's projected page table carries its page table's lock mode, and shows the whole 4K, 2M, and 1G
/// mappings when every leaf is present.
pub proof fn kernel_pagetable_mappings_projection_at(krnl: &KernelK, process: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(process),
        !krnl.prc_mp.spec_index(process).view().zombie,
        krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(process).view().pt_ptr),
    ensures
        ({
            let root = krnl.prc_mp.spec_index(process).view().pt_ptr;
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), root);
            let u = kernel_k_to_kernel_u(*krnl).prc_mp[process].pt;
            &&& kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(process)
            &&& u is Some
            &&& u->Some_0.lock_state == krnl.pt_mp.spec_index(root).lock_state_u()
            &&& table.leaves_present() ==> {
                &&& u->Some_0.mapping_4k == table.mapping_4k()
                &&& u->Some_0.mapping_2m == table.mapping_2m()
                &&& u->Some_0.mapping_1g == table.mapping_1g()
            }
        }),
{
    reveal(kernel_k_to_kernel_u);
    let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(process).view().pt_ptr);
    let u = kernel_k_to_kernel_u(*krnl).prc_mp[process].pt->Some_0;
    if table.leaves_present() {
        assert_maps_equal!(u.mapping_4k, table.mapping_4k(), va => {});
    }
}

/// A live process's projected IOMMU table carries its IOMMU table's lock mode, and shows the whole 4K, 2M, and 1G
/// mappings when every leaf is present.
pub proof fn kernel_iommu_table_mappings_projection_at(krnl: &KernelK, process: RwLockProcessPtr)
    requires
        krnl.prc_mp.dom().contains(process),
        !krnl.prc_mp.spec_index(process).view().zombie,
        krnl.prc_mp.spec_index(process).view().it_ptr is Some,
        krnl.it_mp.dom().contains(krnl.prc_mp.spec_index(process).view().it_ptr->Some_0),
    ensures
        ({
            let table = krnl.it_mp.spec_index(krnl.prc_mp.spec_index(process).view().it_ptr->Some_0);
            let u = kernel_k_to_kernel_u(*krnl).prc_mp[process].it;
            &&& kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(process)
            &&& u is Some
            &&& u->Some_0.lock_state == table.lock_state_u()
            &&& u->Some_0.mapping_2m == Map::<VAddr, MapEntry>::empty() && u->Some_0.mapping_1g == Map::<VAddr, MapEntry>::empty()
            &&& table.view().leaves_present() ==> u->Some_0.mapping_4k == table.view().mapping_4k()
        }),
{
    reveal(kernel_k_to_kernel_u);
    let table = krnl.it_mp.spec_index(krnl.prc_mp.spec_index(process).view().it_ptr->Some_0).view();
    let u = kernel_k_to_kernel_u(*krnl).prc_mp[process].it->Some_0;
    if table.leaves_present() {
        assert_maps_equal!(u.mapping_4k, table.mapping_4k(), va => {});
    }
}

/// A live process's projected IOMMU table shows no 4K mapping once no index path of its IOMMU table names a 4K entry.
pub proof fn kernel_iommu_table_4k_unmapped_projection_at(krnl: &KernelK, process: RwLockProcessPtr)
    requires
        krnl.inv(),
        krnl.prc_mp.dom().contains(process),
        !krnl.prc_mp.spec_index(process).view().zombie,
        krnl.prc_mp.spec_index(process).view().it_ptr is Some,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger krnl.it_mp.spec_index(krnl.prc_mp.spec_index(process).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
                ==> !krnl.it_mp.spec_index(krnl.prc_mp.spec_index(process).view().it_ptr->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(process),
        kernel_k_to_kernel_u(*krnl).prc_mp[process].it is Some,
        forall|iova: VAddr| #![trigger kernel_k_to_kernel_u(*krnl).prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova)]
            !kernel_k_to_kernel_u(*krnl).prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova),
{
    let iommu_table = krnl.prc_mp.spec_index(process).view().it_ptr->Some_0;
    assert(krnl.it_mp.dom().contains(iommu_table)) by { process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, process); };
    iommu_table_objects_wf_at(krnl.it_mp, iommu_table);
    let table = krnl.it_mp.spec_index(iommu_table).view();
    assert forall|iova: VAddr| #![trigger table.mapping_4k().dom().contains(iova)] !table.mapping_4k().dom().contains(iova) by {
        if table.mapping_4k().dom().contains(iova) {
            let l4i = spec_v2l4index(iova);
            let l3i = spec_v2l3index(iova);
            let l2i = spec_v2l2index(iova);
            let l1i = spec_v2l1index(iova);
            assert(iova_4k_valid(iova) && spec_v2l4index(iova) == l4i && spec_v2l3index(iova) == l3i && spec_v2l2index(iova) == l2i && spec_v2l1index(iova) == l1i
                ==> pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && spec_index2va((l4i, l3i, l2i, l1i)) == iova) by (bit_vector);
        }
    };
    kernel_process_projection_at(krnl, process);
}

/// Project the cpu and its running thread while the thread records a share, the objects that share
/// names, the source thread's process, and the target page table's write lock.
pub proof fn share_4k_write_held_implies_share_4k_locked_and_objects_projected(krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0, TypedLockMode::Write),
        krnl.thrd_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { .. }),
        ({
            let caller = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
            krnl.thrd_mp.spec_index(caller).view().syscall_progress.view()->Some_0->Share4k_origin matches Share4kOrigin::IpcPages { peer }
                ==> krnl.thrd_mp.spec_index(peer).view().state is IPC_TRANSIT && krnl.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_partner == caller
        }),
        ({
            let caller = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
            krnl.thrd_mp.spec_index(caller).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k ==> krnl.thrd_mp.spec_index(caller).view().caller is Some
        }),
        krnl.thrd_mp.dom().contains(share_4k_objects_k(*krnl, cpu_id).source_thrd),
        krnl.thrd_mp.dom().contains(share_4k_objects_k(*krnl, cpu_id).quota_thrd),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), share_4k_objects_k(*krnl, cpu_id).source_thrd, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), share_4k_objects_k(*krnl, cpu_id).quota_thrd, TypedLockMode::Write),
        krnl.ctn_mp.dom().contains(share_4k_objects_k(*krnl, cpu_id).target_ctn),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let caller = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
            let objects = share_4k_objects_k(*krnl, cpu_id);
            let target = krnl.prc_mp.spec_index(objects.target);
            &&& share_4k_locked(u, cpu_id)
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(caller)
            &&& u.thrd_mp[caller].syscall_progress == krnl.thrd_mp.spec_index(caller).view().syscall_progress.view()
            &&& share_4k_objects(u, cpu_id) == objects
            &&& u.ctn_mp.dom().contains(objects.target_ctn)
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), objects.target_ctn, TypedLockMode::Write) ==> u.ctn_mp[objects.target_ctn].lock_state is WriteLocked
            &&& objects.transfer_source is Some && typed_lock_map_contains_mode(lctx.container_lock_map(), objects.transfer_source->Some_0, TypedLockMode::Write) ==> {
                &&& u.ctn_mp.dom().contains(objects.transfer_source->Some_0)
                &&& u.ctn_mp[objects.transfer_source->Some_0].lock_state is WriteLocked
            }
            &&& u.thrd_mp.dom().contains(objects.source_thrd)
            &&& u.thrd_mp[objects.source_thrd].owning_prc == krnl.thrd_mp.spec_index(objects.source_thrd).view().owning_prc
            &&& u.ctn_mp[objects.target_ctn].parent == krnl.ctn_mp.spec_index(objects.target_ctn).view_rodata().view().parent
            &&& krnl.prc_mp.dom().contains(objects.target) ==> u.prc_mp[objects.target].owning_ctn == target.view_rodata().view().owning_ctn
            &&& krnl.prc_mp.dom().contains(objects.target) && !target.view().zombie && typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target.view().pt_ptr, TypedLockMode::Write) ==> {
                &&& u.prc_mp.dom().contains(objects.target)
                &&& u.prc_mp[objects.target].pt is Some
                &&& u.prc_mp[objects.target].pt->Some_0.lock_state is WriteLocked
            }
        }),
{
    reveal(kernel_k_to_kernel_u); reveal(LockedArray::typed_lock_map_aligned); reveal(share_4k_objects_k);
    let caller = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller);
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), share_4k_objects_k(*krnl, cpu_id).source_thrd);
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), share_4k_objects_k(*krnl, cpu_id).quota_thrd);
    let pagetable = krnl.prc_mp.spec_index(share_4k_objects_k(*krnl, cpu_id).target).view().pt_ptr;
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) { krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable); }
    let container = share_4k_objects_k(*krnl, cpu_id).target_ctn;
    if typed_lock_map_contains_mode(lctx.container_lock_map(), container, TypedLockMode::Write) { krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), container); }
    if let Some(source) = share_4k_objects_k(*krnl, cpu_id).transfer_source {
        if typed_lock_map_contains_mode(lctx.container_lock_map(), source, TypedLockMode::Write) { krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), source); }
    }
}

/// Scalar process fields of the existing projection, triggered by either concrete or projected lookup.
pub proof fn kernel_process_projection_implies_pcid_owner_zombie_fields(krnl: &KernelK)
    ensures
        forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)] #![trigger kernel_k_to_kernel_u(*krnl).prc_mp[p]]
            krnl.prc_mp.dom().contains(p) ==> {
                let process = krnl.prc_mp.spec_index(p);
                let projected = kernel_k_to_kernel_u(*krnl).prc_mp[p];
                &&& projected.pcid == process.view_rodata().view().pcid
                &&& projected.owning_ctn == process.view_rodata().view().owning_ctn
                &&& projected.zombie == process.view().zombie
            },
{ reveal(kernel_k_to_kernel_u); }

/// The concrete holder count tests the projected last-holder condition at one live process.
pub proof fn process_pcid_counter_wf_implies_sole_live_holder_count(krnl: &KernelK, prc_ptr: RwLockProcessPtr)
    requires
        pcid_counters_objects_wf(krnl.pcid_counters_mp),
        container_pcid_allocator_wf(krnl.ctn_mp, krnl.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(krnl.pcid_allc_mp, krnl.pcid_counters_mp),
        process_pcid_counter_wf(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp),
        process_objects_wf(krnl.prc_mp),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
    ensures ({
        let process = krnl.prc_mp.spec_index(prc_ptr);
        let ctn = process.view_rodata().view().owning_ctn;
        let pcid = process.view().pcid;
        let pcid_counters_table_ptr = pcid_counters_ptr(krnl.ctn_mp.spec_index(ctn).view_rodata().view().pcid_allc_ptr);
        let cell = krnl.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
        (cell.count == 1) == process_sole_live_pcid_holder(kernel_k_to_kernel_u(*krnl), prc_ptr)
    }),
{
    let process = krnl.prc_mp.spec_index(prc_ptr);
    let ctn = process.view_rodata().view().owning_ctn;
    let pcid = process.view().pcid;
    let pcid_counters_table_ptr = pcid_counters_ptr(krnl.ctn_mp.spec_index(ctn).view_rodata().view().pcid_allc_ptr);
    let cell = krnl.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    let holders = cell.holders.view();
    let u = kernel_k_to_kernel_u(*krnl);
    process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, prc_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr);
    pcid_counters_objects_wf_at(krnl.pcid_counters_mp, pcid_counters_table_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    kernel_process_projection_at(krnl, prc_ptr);
    if cell.count == 1 {
        vstd::set::lemma_set_remove_len(holders, prc_ptr);
        holders.remove(prc_ptr).lemma_len0_is_empty();
        assert(process_sole_live_pcid_holder(u, prc_ptr)) by { reveal(process_pcid_counter_wf); reveal(process_objects_wf); kernel_process_projection_implies_pcid_owner_zombie_fields(krnl); };
    }
    assert(krnl.pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn.view() == ctn) by {
        container_pcid_allocator_wf_container_at(krnl.ctn_mp, krnl.pcid_allc_mp, ctn);
        pcid_allocator_pcid_counters_wf_at(krnl.pcid_allc_mp, krnl.pcid_counters_mp,
            krnl.ctn_mp.spec_index(ctn).view_rodata().view().pcid_allc_ptr);
    }
    if process_sole_live_pcid_holder(u, prc_ptr) {
        assert(holders.subset_of(set![prc_ptr])) by {
            reveal(process_pcid_counter_wf); reveal(container_pcid_allocator_wf); reveal(pcid_allocator_pcid_counters_wf); reveal(process_objects_wf);
            kernel_process_projection_implies_pcid_owner_zombie_fields(krnl);
        };
        vstd::set_lib::lemma_len_subset(holders, set![prc_ptr]);
        broadcast use vstd::set::lemma_set_empty_len;
        vstd::set::lemma_set_insert_len(Set::<RwLockProcessPtr>::empty(), prc_ptr);
    }
}
} // verus!
