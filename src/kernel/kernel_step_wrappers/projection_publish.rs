use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

verus! {
pub proof fn kernel_process_published_and_parent_unlocked_implies_u_step(
    before: &KernelK, after: &KernelK, lctx: &LocalContext, parent: RwLockProcessPtr, child: RwLockProcessPtr, thread: RwLockThreadPtr, container: RwLockContainerPtr,
    table: RwLockPageTableRoot, iommu: Option<RwLockPageTableRoot>, pcid_allocator: RwLockPcidAllocatorPtr, pcid: Pcid, progress: Option<SyscallProgress>,
)
    requires
        before.inv(),
        typed_lock_maps_aligned(after, lctx),
        *after == (KernelK { pg_arr: after.pg_arr, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ctn_mp: after.ctn_mp,
            pt_mp: after.pt_mp, pt_lower: after.pt_lower, it_mp: after.it_mp, pcid_allc_mp: after.pcid_allc_mp, ..*before }),
        before.prc_mp.dom().contains(parent),
        !before.prc_mp.dom().contains(child),
        after.prc_mp.dom() == before.prc_mp.dom().insert(child),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> {
            &&& after.prc_mp.spec_index(p).view_rodata() == before.prc_mp.spec_index(p).view_rodata()
            &&& after.prc_mp.spec_index(p).view().uppertree_seq == before.prc_mp.spec_index(p).view().uppertree_seq
            &&& after.prc_mp.spec_index(p).view_ghost().subtree_set.view() == if before.prc_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(p) {
                before.prc_mp.spec_index(p).view_ghost().subtree_set.view().insert(child)
            } else { before.prc_mp.spec_index(p).view_ghost().subtree_set.view() }
            &&& after.prc_mp.spec_index(p).view() == (Process { children: after.prc_mp.spec_index(p).view().children, ..before.prc_mp.spec_index(p).view() })
            &&& after.prc_mp.spec_index(p).view().children.view() == if p == parent { before.prc_mp.spec_index(p).view().children.view().push(child) } else { before.prc_mp.spec_index(p).view().children.view() }
            &&& after.prc_mp.spec_index(p).being_killed() == before.prc_mp.spec_index(p).being_killed()
            &&& if p == parent { after.prc_mp.spec_index(p).locking_thread() is None } else { after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread() }
        },
        typed_lock_map_contains_mode(lctx.process_lock_map(), child, TypedLockMode::Write),
        !after.prc_mp.spec_index(child).being_killed(),
        !after.prc_mp.spec_index(child).view().zombie,
        after.prc_mp.spec_index(child).view().pt_ptr == table,
        after.prc_mp.spec_index(child).view().it_ptr == iommu,
        after.prc_mp.spec_index(child).view().quota_4k == 0,
        after.prc_mp.spec_index(child).view().quota_2m == 0,
        after.prc_mp.spec_index(child).view().quota_1g == 0,
        after.prc_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.prc_mp.spec_index(child).view_rodata().view().owning_ctn == container,
        after.prc_mp.spec_index(child).view_rodata().view().depth == before.prc_mp.spec_index(parent).view_rodata().view().depth + 1,
        after.prc_mp.spec_index(child).view_rodata().view().pcid == pcid,
        after.prc_mp.spec_index(child).view().children.view() == Seq::<RwLockProcessPtr>::empty(),
        after.prc_mp.spec_index(child).view().owned_thrds.view() == Seq::<RwLockThreadPtr>::empty(),
        after.prc_mp.spec_index(child).view().uppertree_seq.view() == before.prc_mp.spec_index(parent).view().uppertree_seq.view().push(parent),
        after.prc_mp.spec_index(child).view_ghost().subtree_set.view().is_empty(),
        before.thrd_mp.spec_index(thread).view().quota_4k >= if iommu is Some { 5usize } else { 3usize },
        after.thrd_mp.unchanged_except(&before.thrd_mp, thread),
        kernel_thread_quota_4k_changed(before, after, thread, if iommu is Some { -5 } else { -3 }),
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
        after.thrd_mp.spec_index(thread).locking_thread() == before.thrd_mp.spec_index(thread).locking_thread(),
        after.ctn_mp.unchanged_except(&before.ctn_mp, container),
        after.ctn_mp.spec_index(container).view_rodata() == before.ctn_mp.spec_index(container).view_rodata(),
        after.ctn_mp.spec_index(container).view_ghost() == (ContainerGhost { owned_prcs: after.ctn_mp.spec_index(container).view_ghost().owned_prcs, ..before.ctn_mp.spec_index(container).view_ghost() }),
        after.ctn_mp.spec_index(container).being_killed() == before.ctn_mp.spec_index(container).being_killed(),
        after.ctn_mp.spec_index(container).locking_thread() == before.ctn_mp.spec_index(container).locking_thread(),
        after.ctn_mp.spec_index(container).write_owner_u() == before.ctn_mp.spec_index(container).write_owner_u(),
        after.ctn_mp.spec_index(container).view() == before.ctn_mp.spec_index(container).view(),
        after.ctn_mp.spec_index(container).view_ghost().owned_prcs.view() == before.ctn_mp.spec_index(container).view_ghost().owned_prcs.view().insert(child),
        before.ctn_mp.spec_index(container).view_rodata().view().pcid_allc_ptr == pcid_allocator,
        after.pcid_allc_mp.unchanged_except(&before.pcid_allc_mp, pcid_allocator),
        PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(pcid),
        forall|id: Pcid| #![trigger PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(id)]
            PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(id) ==> pcid <= id,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().alloc_ensures(&before.pcid_allc_mp.spec_index(pcid_allocator).view(), child, pcid),
        after.pcid_allc_mp.spec_index(pcid_allocator).locking_thread() is None,
        after.pt_mp.dom() == before.pt_mp.dom().insert(table),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p) ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Write),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), table).is_empty(),
        after.pt_mp.spec_index(table).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        iommu is None ==> after.it_mp == before.it_mp,
        iommu matches Some(t) ==> {
            &&& after.it_mp.dom() == before.it_mp.dom().insert(t)
            &&& forall|p: RwLockPageTableRoot| #![trigger after.it_mp.spec_index(p)] before.it_mp.dom().contains(p) ==> after.it_mp.spec_index(p) == before.it_mp.spec_index(p)
            &&& typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write)
            &&& after.it_mp.spec_index(t).view().is_empty()
            &&& after.it_mp.spec_index(t).view().did is None
        },
    ensures
        forall|c: CpuId| #![trigger kernel_k_to_kernel_u(*before).cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> kernel_k_to_kernel_u(*before).cpu_arr[c as int] == (CpuU {
            lock_state: before.cpu_arr.spec_index(c).value.lock_state_u(), owning_ctn: before.cpu_arr.spec_index(c).value.view().view().owning_ctn,
            state: before.cpu_arr.spec_index(c).value.view().view().state, current_prc: before.cpu_arr.spec_index(c).value.view().view().current_prc,
            current_thrd: before.cpu_arr.spec_index(c).value.view().view().current_thrd, being_killed: before.cpu_arr.spec_index(c).value.being_killed(),
            op: before.cpu_op.view().view()[c as int],
        }),
        ({
            let entry = before.thrd_mp.spec_index(thread);
            let t = entry.view();
            kernel_k_to_kernel_u(*before).thrd_mp[thread] == (ThreadU {
                lock_state: entry.lock_state_u(), state: t.state, caller: t.caller, callee: t.callee, owning_ctn: t.owning_ctn, owning_prc: t.owning_prc,
                last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g, edp_descriptors: t.edp_descriptors.view(),
                blocking_edp_ptr: t.blocking_edp_ptr, ipc_payload: t.ipc_payload, pager_edp_idx: t.pager_edp_idx, pending_ret: t.pending_ret,
                regs: match t.state { ThreadState::RUNNING { cpu_id } => if before.cpu_op.view().view()[cpu_id as int] is User { before.cpu_regs.view().view()[cpu_id as int] } else { before.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                syscall_progress: t.syscall_progress.view(), being_killed: entry.being_killed(),
            })
        }),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            let ancestors = pre.prc_mp[parent].uppertree_seq.push(parent);
            let empty_table = PageTableU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() };
            let cost: usize = if (iommu is Some) { 5 } else { 3 };
            &&& pre.prc_mp.dom().contains(parent)
            &&& !pre.prc_mp.dom().contains(child)
            &&& pre.thrd_mp.dom().contains(thread)
            &&& pre.thrd_mp[thread].syscall_progress == before.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& pre.ctn_mp.dom().contains(container)
            &&& pre.thrd_mp[thread].quota_4k >= cost
            &&& pre.ctn_mp[container].free_pcids.contains(pcid)
            &&& forall|p: Pcid| #![trigger pre.ctn_mp[container].free_pcids.contains(p)] pre.ctn_mp[container].free_pcids.contains(p) ==> pcid <= p
            &&& post.ctn_mp[container].free_pcids == pre.ctn_mp[container].free_pcids.remove(pcid)
            &&& post.prc_mp.dom() == pre.prc_mp.dom().insert(child)
            &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp[p]] pre.prc_mp.dom().contains(p) ==> post.prc_mp[p] == (ProcessU {
                lock_state: if p == parent { LockStateU::Unlocked } else { pre.prc_mp[p].lock_state },
                children: if p == parent { pre.prc_mp[p].children.push(child) } else { pre.prc_mp[p].children },
                subtree_set: if ancestors.contains(p) { pre.prc_mp[p].subtree_set.insert(child) } else { pre.prc_mp[p].subtree_set },
                ..pre.prc_mp[p]
            })
            &&& post.prc_mp[child] == (ProcessU {
                lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, zombie: false, pt: Some(empty_table),
                it: if (iommu is Some) { Some(empty_table) } else { None }, pcid, owning_ctn: container,
                quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent), children: Seq::empty(),
                depth: (pre.prc_mp[parent].depth + 1) as usize, uppertree_seq: ancestors,
                subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
            })
            &&& post == (KernelU {
                prc_mp: post.prc_mp,
                ctn_mp: pre.ctn_mp.insert(container, ContainerU {
                    owned_prcs: pre.ctn_mp[container].owned_prcs.insert(child),
                    free_pcids: post.ctn_mp[container].free_pcids, pcid_allc_lock: LockStateU::Unlocked, ..pre.ctn_mp[container]
                }),
                thrd_mp: pre.thrd_mp.insert(thread, ThreadU { quota_4k: (pre.thrd_mp[thread].quota_4k - cost) as usize, syscall_progress: progress, ..pre.thrd_mp[thread] }),
                ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(before); kernel_thread_projection_at(before, thread);
    after.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), child);
    after.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    if let Some(t) = iommu { after.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), t); }
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
    kernel_process_published_and_parent_unlocked_implies_u_thread_map(before, after, thread, iommu, progress);
    kernel_process_published_and_parent_unlocked_implies_u_container_map(before, after, child, container, pcid_allocator, pcid);
    kernel_process_published_and_parent_unlocked_implies_u_process_map(before, after, parent, child, container, table, iommu, lctx.cpu_id());
    kernel_process_projection_at(after, child);
}

/// Publishing a process projects to the thread map with only `thread` charged the publication cost and given `progress`.
proof fn kernel_process_published_and_parent_unlocked_implies_u_thread_map(
    before: &KernelK, after: &KernelK, thread: RwLockThreadPtr, iommu: Option<RwLockPageTableRoot>, progress: Option<SyscallProgress>,
)
    requires
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        before.thrd_mp.spec_index(thread).view().quota_4k >= if iommu is Some { 5usize } else { 3usize },
        after.thrd_mp.unchanged_except(&before.thrd_mp, thread),
        kernel_thread_quota_4k_changed(before, after, thread, if iommu is Some { -5 } else { -3 }),
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
        after.thrd_mp.spec_index(thread).locking_thread() == before.thrd_mp.spec_index(thread).locking_thread(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let cost: usize = if (iommu is Some) { 5 } else { 3 };
            kernel_k_to_kernel_u(*after).thrd_mp == pre.thrd_mp.insert(thread, ThreadU { quota_4k: (pre.thrd_mp[thread].quota_4k - cost) as usize, syscall_progress: progress, ..pre.thrd_mp[thread] })
        }),
{
    reveal(kernel_thread_quota_4k_changed); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let cost: usize = if iommu is Some { 5 } else { 3 };
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thread, ThreadU {
        quota_4k: (pre.thrd_mp[thread].quota_4k - cost) as usize, syscall_progress: progress, ..pre.thrd_mp[thread]
    }), t => { if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } });
}

/// Publishing a process projects to the container map with only `container` owning `child` and giving up the pcid.
proof fn kernel_process_published_and_parent_unlocked_implies_u_container_map(
    before: &KernelK, after: &KernelK, child: RwLockProcessPtr, container: RwLockContainerPtr, pcid_allocator: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        container_pcid_allocator_wf(before.ctn_mp, before.pcid_allc_mp),
        pcid_allocator_objects_wf(before.pcid_allc_mp),
        *after == (KernelK { pg_arr: after.pg_arr, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ctn_mp: after.ctn_mp,
            pt_mp: after.pt_mp, pt_lower: after.pt_lower, it_mp: after.it_mp, pcid_allc_mp: after.pcid_allc_mp, ..*before }),
        after.ctn_mp.unchanged_except(&before.ctn_mp, container),
        after.ctn_mp.spec_index(container).view_rodata() == before.ctn_mp.spec_index(container).view_rodata(),
        after.ctn_mp.spec_index(container).view_ghost() == (ContainerGhost { owned_prcs: after.ctn_mp.spec_index(container).view_ghost().owned_prcs, ..before.ctn_mp.spec_index(container).view_ghost() }),
        after.ctn_mp.spec_index(container).being_killed() == before.ctn_mp.spec_index(container).being_killed(),
        after.ctn_mp.spec_index(container).locking_thread() == before.ctn_mp.spec_index(container).locking_thread(),
        after.ctn_mp.spec_index(container).write_owner_u() == before.ctn_mp.spec_index(container).write_owner_u(),
        after.ctn_mp.spec_index(container).view() == before.ctn_mp.spec_index(container).view(),
        after.ctn_mp.spec_index(container).view_ghost().owned_prcs.view() == before.ctn_mp.spec_index(container).view_ghost().owned_prcs.view().insert(child),
        before.ctn_mp.spec_index(container).view_rodata().view().pcid_allc_ptr == pcid_allocator,
        after.pcid_allc_mp.unchanged_except(&before.pcid_allc_mp, pcid_allocator),
        PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(pcid),
        forall|id: Pcid| #![trigger PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(id)]
            PcidAllocator::free_pcids(before.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.view()).contains(id) ==> pcid <= id,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().alloc_ensures(&before.pcid_allc_mp.spec_index(pcid_allocator).view(), child, pcid),
        after.pcid_allc_mp.spec_index(pcid_allocator).locking_thread() is None,
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            &&& pre.ctn_mp[container].free_pcids.contains(pcid)
            &&& forall|p: Pcid| #![trigger pre.ctn_mp[container].free_pcids.contains(p)] pre.ctn_mp[container].free_pcids.contains(p) ==> pcid <= p
            &&& post.ctn_mp[container].free_pcids == pre.ctn_mp[container].free_pcids.remove(pcid)
            &&& post.ctn_mp == pre.ctn_mp.insert(container, ContainerU {
                owned_prcs: pre.ctn_mp[container].owned_prcs.insert(child), free_pcids: post.ctn_mp[container].free_pcids, pcid_allc_lock: LockStateU::Unlocked,
                ..pre.ctn_mp[container]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_container_projection_at(before, container); kernel_container_projection_at(after, container);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(container, ContainerU {
        owned_prcs: pre.ctn_mp[container].owned_prcs.insert(child), free_pcids: post.ctn_mp[container].free_pcids, pcid_allc_lock: LockStateU::Unlocked,
        ..pre.ctn_mp[container]
    }), c => { if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); reveal(container_pcid_allocator_wf); } });
    assert(post.ctn_mp[container].free_pcids =~= pre.ctn_mp[container].free_pcids.remove(pcid)) by { pcid_allocator_objects_wf_at(before.pcid_allc_mp, pcid_allocator); };
}

/// Publishing a process projects to the process map with `child` added write-locked under `parent`, `parent` unlocked,
/// and `child` recorded in every ancestor's subtree.
proof fn kernel_process_published_and_parent_unlocked_implies_u_process_map(
    before: &KernelK, after: &KernelK, parent: RwLockProcessPtr, child: RwLockProcessPtr, container: RwLockContainerPtr, table: RwLockPageTableRoot,
    iommu: Option<RwLockPageTableRoot>, cpu_id: CpuId,
)
    requires
        process_pagetable_wf(before.prc_mp, before.pt_mp),
        process_iommu_table_wf(before.prc_mp, before.it_mp),
        before.prc_mp.dom().contains(parent),
        !before.prc_mp.dom().contains(child),
        after.prc_mp.dom() == before.prc_mp.dom().insert(child),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> {
            &&& after.prc_mp.spec_index(p).view_rodata() == before.prc_mp.spec_index(p).view_rodata()
            &&& after.prc_mp.spec_index(p).view().uppertree_seq == before.prc_mp.spec_index(p).view().uppertree_seq
            &&& after.prc_mp.spec_index(p).view_ghost().subtree_set.view() == if before.prc_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(p) {
                before.prc_mp.spec_index(p).view_ghost().subtree_set.view().insert(child)
            } else { before.prc_mp.spec_index(p).view_ghost().subtree_set.view() }
            &&& after.prc_mp.spec_index(p).view() == (Process { children: after.prc_mp.spec_index(p).view().children, ..before.prc_mp.spec_index(p).view() })
            &&& after.prc_mp.spec_index(p).view().children.view() == if p == parent { before.prc_mp.spec_index(p).view().children.view().push(child) } else { before.prc_mp.spec_index(p).view().children.view() }
            &&& after.prc_mp.spec_index(p).being_killed() == before.prc_mp.spec_index(p).being_killed()
            &&& if p == parent { after.prc_mp.spec_index(p).locking_thread() is None } else { after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread() }
        },
        after.prc_mp.spec_index(child).wlocked_by_thread(cpu_id),
        !after.prc_mp.spec_index(child).being_killed(),
        !after.prc_mp.spec_index(child).view().zombie,
        after.prc_mp.spec_index(child).view().pt_ptr == table,
        after.prc_mp.spec_index(child).view().it_ptr == iommu,
        after.prc_mp.spec_index(child).view().quota_4k == 0,
        after.prc_mp.spec_index(child).view().quota_2m == 0,
        after.prc_mp.spec_index(child).view().quota_1g == 0,
        after.prc_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.prc_mp.spec_index(child).view_rodata().view().owning_ctn == container,
        after.prc_mp.spec_index(child).view_rodata().view().depth == before.prc_mp.spec_index(parent).view_rodata().view().depth + 1,
        after.prc_mp.spec_index(child).view().children.view() == Seq::<RwLockProcessPtr>::empty(),
        after.prc_mp.spec_index(child).view().owned_thrds.view() == Seq::<RwLockThreadPtr>::empty(),
        after.prc_mp.spec_index(child).view().uppertree_seq.view() == before.prc_mp.spec_index(parent).view().uppertree_seq.view().push(parent),
        after.prc_mp.spec_index(child).view_ghost().subtree_set.view().is_empty(),
        after.pt_mp.dom() == before.pt_mp.dom().insert(table),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p) ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        after.pt_mp.spec_index(table).wlocked_by_thread(cpu_id),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), table).is_empty(),
        after.pt_mp.spec_index(table).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        iommu is None ==> after.it_mp == before.it_mp,
        iommu matches Some(t) ==> {
            &&& after.it_mp.dom() == before.it_mp.dom().insert(t)
            &&& forall|p: RwLockPageTableRoot| #![trigger after.it_mp.spec_index(p)] before.it_mp.dom().contains(p) ==> after.it_mp.spec_index(p) == before.it_mp.spec_index(p)
            &&& after.it_mp.spec_index(t).wlocked_by_thread(cpu_id)
            &&& after.it_mp.spec_index(t).view().is_empty()
            &&& after.it_mp.spec_index(t).view().did is None
        },
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            let ancestors = pre.prc_mp[parent].uppertree_seq.push(parent);
            let empty_table = PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() };
            &&& post.prc_mp.dom() == pre.prc_mp.dom().insert(child)
            &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp[p]] pre.prc_mp.dom().contains(p) ==> post.prc_mp[p] == (ProcessU {
                lock_state: if p == parent { LockStateU::Unlocked } else { pre.prc_mp[p].lock_state },
                children: if p == parent { pre.prc_mp[p].children.push(child) } else { pre.prc_mp[p].children },
                subtree_set: if ancestors.contains(p) { pre.prc_mp[p].subtree_set.insert(child) } else { pre.prc_mp[p].subtree_set },
                ..pre.prc_mp[p]
            })
            &&& post.prc_mp[child] == (ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false, pt: Some(empty_table),
                it: if (iommu is Some) { Some(empty_table) } else { None }, pcid: post.prc_mp[child].pcid, owning_ctn: container,
                quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent), children: Seq::empty(),
                depth: (pre.prc_mp[parent].depth + 1) as usize, uppertree_seq: ancestors,
                subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_process_projection_at(before, parent); kernel_process_projection_at(after, child);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let ancestors = pre.prc_mp[parent].uppertree_seq.push(parent);
    assert_maps_equal!(post.prc_mp, Map::new(pre.prc_mp.dom(), |p: RwLockProcessPtr| ProcessU {
        lock_state: if p == parent { LockStateU::Unlocked } else { pre.prc_mp[p].lock_state },
        children: if p == parent { pre.prc_mp[p].children.push(child) } else { pre.prc_mp[p].children },
        subtree_set: if ancestors.contains(p) { pre.prc_mp[p].subtree_set.insert(child) } else { pre.prc_mp[p].subtree_set }, ..pre.prc_mp[p]
    }).insert(child, post.prc_mp[child]), p => {
        if before.prc_mp.dom().contains(p) {
            kernel_process_projection_at(before, p); kernel_process_projection_at(after, p);
            process_pagetable_wf_process_at(before.prc_mp, before.pt_mp, p); process_iommu_table_wf_process_at(before.prc_mp, before.it_mp, p);
        }
    });
    assert_maps_equal!(post.prc_mp[child].pt->Some_0.mapping_4k, Map::empty(), va => {});
    assert_maps_equal!(post.prc_mp[child].pt->Some_0.mapping_2m, Map::empty(), va => {});
    assert_maps_equal!(post.prc_mp[child].pt->Some_0.mapping_1g, Map::empty(), va => {});
    assert_maps_equal!(post.prc_mp[child].pt->Some_0.pci_functions, Map::empty(), f => {});
    if iommu is Some { assert_maps_equal!(post.prc_mp[child].it->Some_0.mapping_4k, Map::empty(), va => {}); }
}

pub proof fn kernel_thread_quota_and_page_owner_changed_implies_u_step(pre: &KernelK, post: &KernelK, lctx: &LocalContext, thread: RwLockThreadPtr, source: RwLockContainerPtr, target: RwLockContainerPtr, page: PagePtr, table: RwLockPageTableRoot)
    requires
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        post.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thread, TypedLockMode::Write),
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..*pre }),
        source != target,
        pre.ctn_mp.dom().contains(source),
        pre.ctn_mp.dom().contains(target),
        pre.ctn_mp.spec_index(source).view().owned_pgs.view().contains(page),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) ==> {
            &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
            &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
            &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
            &&& post.ctn_mp.spec_index(c).write_owner_u() == pre.ctn_mp.spec_index(c).write_owner_u()
            &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
            &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            &&& post.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == source { pre.ctn_mp.spec_index(c).view().owned_pgs.view().remove(page) }
                else if c == target { pre.ctn_mp.spec_index(c).view().owned_pgs.view().insert(page) } else { pre.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        kernel_thread_quota_4k_changed(pre, post, thread, -1),
        post.thrd_mp.spec_index(thread).view().syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress,
        post.pt_mp.unchanged_except(&pre.pt_mp, table),
        post.pt_lower.view() == pre.pt_lower.view().insert(table, post.pt_lower.view().spec_index(table)),
        pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        post.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Write),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_1g(),
        post.pt_mp.spec_index(table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(table).view().higher.pci.mapping_counts(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            let owner = pre.pt_mp.spec_index(table).view().higher.prc_ptr;
            &&& a.thrd_mp.dom().contains(thread)
            &&& a.thrd_mp[thread].lock_state is WriteLocked
            &&& a.thrd_mp[thread].quota_4k > 0
            &&& a.ctn_mp.dom().contains(source) && a.ctn_mp.dom().contains(target)
            &&& a.ctn_mp[source].owned_pgs.difference(b.ctn_mp[source].owned_pgs).len() == 1
            &&& b.ctn_mp[source].owned_pgs.subset_of(a.ctn_mp[source].owned_pgs)
            &&& b.ctn_mp[target].owned_pgs == a.ctn_mp[target].owned_pgs.union(a.ctn_mp[source].owned_pgs.difference(b.ctn_mp[source].owned_pgs))
            &&& b == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { quota_4k: (a.thrd_mp[thread].quota_4k - 1) as usize, ..a.thrd_mp[thread] }),
                ctn_mp: a.ctn_mp.insert(source, ContainerU { owned_pgs: a.ctn_mp[source].owned_pgs.remove(page), ..a.ctn_mp[source] })
                    .insert(target, ContainerU { owned_pgs: a.ctn_mp[target].owned_pgs.insert(page), ..a.ctn_mp[target] }),
                prc_mp: if a.prc_mp.dom().contains(owner) && a.prc_mp[owner].pt is Some {
                    a.prc_mp.insert(owner, ProcessU {
                        pt: Some(PageTableU { pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks, ..a.prc_mp[owner].pt->Some_0 }),
                        ..a.prc_mp[owner]
                    })
                } else { a.prc_mp },
                ..a
            })
        }),
{
    pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thread);
    kernel_thread_quota_and_page_owner_changed_implies_u_process_map(pre, post, lctx, table);
    kernel_thread_quota_and_page_owner_changed_implies_u_thread_map(pre, post, lctx, thread);
    kernel_thread_quota_and_page_owner_changed_implies_u_container_map(pre, post, source, target, page);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_quota_4k_changed);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    if pre.thrd_mp.dom().contains(thread) { kernel_thread_projection_at(pre, thread); }
    if pre.ctn_mp.dom().contains(source) { kernel_container_projection_at(pre, source); }
    assert_seqs_equal!(b.cpu_arr == a.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(b.edp_mp, a.edp_mp, p => {
        if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
    });
    assert_sets_equal!(a.ctn_mp[source].owned_pgs.difference(b.ctn_mp[source].owned_pgs), set![page]);
    assert_sets_equal!(b.ctn_mp[target].owned_pgs, a.ctn_mp[target].owned_pgs.union(a.ctn_mp[source].owned_pgs.difference(b.ctn_mp[source].owned_pgs)));
}

/// Copying one present source entry into an absent target address, with both tables held in either mode, and replacing
/// `progress_thread`'s progress changes only the target pagetable's 4K mapping and that thread's progress.
pub proof fn kernel_4k_mapping_copied_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, source: RwLockProcessPtr, target: RwLockProcessPtr,
    source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot, source_va: VAddr, target_va: VAddr, progress_thread: RwLockThreadPtr,
)
    requires
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        typed_lock_maps_aligned(pre, lctx),
        source != target,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pt_ptr == source_table,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_table, TypedLockMode::Read) || typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_table, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Read) || typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Write),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k().dom().contains(source_va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k()[source_va].present,
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k().dom().contains(target_va) || !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k()[target_va].present,
        *post == (KernelK { pg_arr: post.pg_arr, pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(progress_thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, progress_thread),
        post.thrd_mp.spec_index(progress_thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(progress_thread).view().syscall_progress, ..pre.thrd_mp.spec_index(progress_thread).view() }),
        post.thrd_mp.spec_index(progress_thread).locking_thread() == pre.thrd_mp.spec_index(progress_thread).locking_thread(),
        post.thrd_mp.spec_index(progress_thread).being_killed() == pre.thrd_mp.spec_index(progress_thread).being_killed(),
        post.pt_mp.unchanged_except(&pre.pt_mp, target_table),
        post.pt_mp.spec_index(target_table).locking_thread() == pre.pt_mp.spec_index(target_table).locking_thread(),
        post.pt_lower.view() == pre.pt_lower.view().insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).lower.pt_window_locks,
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k().insert(target_va, whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k()[source_va]),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let b = kernel_k_to_kernel_u(*post);
            &&& a.prc_mp.dom().contains(source) && a.prc_mp.dom().contains(target)
            &&& a.prc_mp[source].pt is Some && a.prc_mp[target].pt is Some
            &&& (a.prc_mp[source].pt->Some_0.lock_state is ReadLocked || a.prc_mp[source].pt->Some_0.lock_state is WriteLocked)
            &&& (a.prc_mp[target].pt->Some_0.lock_state is ReadLocked || a.prc_mp[target].pt->Some_0.lock_state is WriteLocked)
            &&& a.prc_mp[source].pt->Some_0.mapping_4k.dom().contains(source_va)
            &&& !a.prc_mp[target].pt->Some_0.mapping_4k.dom().contains(target_va)
            &&& a.thrd_mp.dom().contains(progress_thread)
            &&& a.thrd_mp[progress_thread].syscall_progress == pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()
            &&& b == (KernelU {
                thrd_mp: a.thrd_mp.insert(progress_thread, ThreadU {
                    syscall_progress: post.thrd_mp.spec_index(progress_thread).view().syscall_progress.view(), ..a.thrd_mp[progress_thread]
                }),
                prc_mp: a.prc_mp.insert(target, ProcessU {
                    pt: Some(PageTableU { mapping_4k: a.prc_mp[target].pt->Some_0.mapping_4k.insert(target_va, a.prc_mp[source].pt->Some_0.mapping_4k[source_va]),
                        ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
                }),
                ..a
            })
        }),
{
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_table, TypedLockMode::Write) { pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), source_table); }
    else { pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), source_table); }
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Write) { pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_table); }
    else { pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_table); }
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    if pre.prc_mp.dom().contains(source) { kernel_process_projection_at(pre, source); }
    if pre.prc_mp.dom().contains(target) { kernel_process_projection_at(pre, target); }
    if pre.thrd_mp.dom().contains(progress_thread) { kernel_thread_projection_at(pre, progress_thread); }
    assert_seqs_equal!(b.cpu_arr == a.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(b.ctn_mp, a.ctn_mp, p => {
        if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); } if post.ctn_mp.dom().contains(p) { kernel_container_projection_at(post, p); }
    });
    assert_maps_equal!(b.thrd_mp, a.thrd_mp.insert(progress_thread, ThreadU {
        syscall_progress: post.thrd_mp.spec_index(progress_thread).view().syscall_progress.view(), ..a.thrd_mp[progress_thread]
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } });
    assert_maps_equal!(b.edp_mp, a.edp_mp, p => {
        if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
    });
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(target, ProcessU {
        pt: Some(PageTableU { mapping_4k: a.prc_mp[target].pt->Some_0.mapping_4k.insert(target_va, a.prc_mp[source].pt->Some_0.mapping_4k[source_va]),
            ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_pagetable_wf);
        if p == target {
            assert_maps_equal!(b.prc_mp[target].pt->Some_0.mapping_4k,
                a.prc_mp[target].pt->Some_0.mapping_4k.insert(target_va, a.prc_mp[source].pt->Some_0.mapping_4k[source_va]), va => {});
        }
    });
}

/// Project thread publication together with releasing the caller's observable locks; with a released source process,
/// the source's and `prc_ptr`'s page tables take their window lock states from `post`.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers,
    edp_ptr: Option<RwLockEndpointPtr>, release_source_process: Option<RwLockProcessPtr>, staging_progress: Option<SyscallProgress>,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        release_source_process matches Some(source) ==> source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == match release_source_process { Some(source) => source, None => prc_ptr },
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> if edp_ptr == Some(p) { post.edp_mp.spec_index(p).locking_thread() is None } else { post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if release_source_process is Some && (p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr || p == pre.prc_mp.spec_index(release_source_process->Some_0).view().pt_ptr)
                { post.pt_mp.spec_index(p).locking_thread() is None }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if release_source_process is Some && pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> if i == cpu_id { post.cpu_arr.spec_index(i).value.locking_thread() is None } else { post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        ({
            let c = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
        }),
        pre.thrd_mp.dom().contains(thrd_ptr) ==> {
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].edp_descriptors == pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_prc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        },
        kernel_k_to_kernel_u(*post).prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr,
        release_source_process matches Some(source) ==> {
            &&& kernel_k_to_kernel_u(*pre).prc_mp[source].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks
            &&& kernel_k_to_kernel_u(*pre).prc_mp[prc_ptr].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks
        },
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            kernel_u_new_thread_changed(KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
                prc_mp: match release_source_process {
                    Some(source) => old_u.prc_mp.insert(source, ProcessU {
                        pt: Some(PageTableU {
                            lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks,
                            ..old_u.prc_mp[source].pt->Some_0
                        }), ..old_u.prc_mp[source]
                    }).insert(prc_ptr, ProcessU {
                        lock_state: mode, pt: Some(PageTableU {
                            lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks,
                            ..old_u.prc_mp[prc_ptr].pt->Some_0
                        }),
                        it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                        ..old_u.prc_mp[prc_ptr]
                    }),
                    None => old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
                },
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                edp_mp: match edp_ptr {
                    Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
                    None => old_u.edp_mp,
                },
                ..old_u
            }, kernel_k_to_kernel_u(*post), prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let mode = LockStateU::Unlocked;
    let pre_u = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
        prc_mp: match release_source_process {
            Some(source) => old_u.prc_mp.insert(source, ProcessU {
                pt: Some(PageTableU {
                    lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks,
                    ..old_u.prc_mp[source].pt->Some_0
                }), ..old_u.prc_mp[source]
            }).insert(prc_ptr, ProcessU {
                lock_state: mode, pt: Some(PageTableU {
                    lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks,
                    ..old_u.prc_mp[prc_ptr].pt->Some_0
                }),
                it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                ..old_u.prc_mp[prc_ptr]
            }),
            None => old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
        },
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        edp_mp: match edp_ptr {
            Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
            None => old_u.edp_mp,
        },
        ..old_u
    };
    let post_u = kernel_k_to_kernel_u(*post);
    assert(pre.prc_mp.dom().contains(prc_ptr) && post.prc_mp.dom() == pre.prc_mp.dom() && pre.thrd_mp.dom().contains(thrd_ptr) && post.thrd_mp.dom().contains(new_thrd_ptr)
        && post.edp_mp.dom() == pre.edp_mp.dom() && (edp_ptr is Some ==> pre.edp_mp.dom().contains(edp_ptr->Some_0)) && pre.ctn_mp.dom().contains(ctn_ptr) && !pre.thrd_mp.dom().contains(new_thrd_ptr)
        && pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k > 0 && post.cpu_tlb.view() == pre.cpu_tlb.view() && post.iommu_tlb.view() == pre.iommu_tlb.view() && post.dflt_pt == pre.dflt_pt && post.pci_bars == pre.pci_bars
        && post.irt.view().owners() == pre.irt.view().owners() && post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()) by { reveal(kernel_new_thread_fields); };
    kernel_cpu_projection_at(post, cpu_id); kernel_cpu_projection_at(pre, cpu_id); kernel_process_projection_at(post, prc_ptr);
    if let Some(source) = release_source_process {
        kernel_process_projection_at(post, source); kernel_process_projection_at(pre, source);
        assert(pre.pt_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr) && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(source).view().pt_ptr)) by {
            reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        };
        kernel_process_projection_at(pre, prc_ptr);
    }
    kernel_thread_projection_at(pre, thrd_ptr);
    if let Some(e) = edp_ptr { kernel_endpoint_projection_at(post, e); kernel_endpoint_projection_at(pre, e); }
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
    assert(post_u.prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr
        && kernel_u_new_thread_changed(pre_u, post_u, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress)) by {
        kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(pre, post, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, new_thrd_ptr, initial_regs, edp_ptr, staging_progress);
        kernel_new_thread_fields_and_unlocks_implies_u_thread_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress);
        kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress);
        kernel_new_thread_fields_and_unlocks_implies_u_container_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress, None);
        kernel_new_thread_fields_and_unlocks_implies_u_process_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress, release_source_process);
        reveal(kernel_u_new_thread_changed);
        kernel_new_thread_fields_implies_u_new_thread_entry(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress);
    };
}

/// Thread publication with the caller's cpu released projects to the cpu array with only that cpu unlocked and its running
/// state taken from `post`.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> if i == cpu_id { post.cpu_arr.spec_index(i).value.locking_thread() is None } else { post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
    ensures
        kernel_k_to_kernel_u(*post).cpu_arr == kernel_k_to_kernel_u(*pre).cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: post.cpu_op.view().view()[cpu_id as int], ..kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int] }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(post_u.cpu_arr == old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(post, i as usize); kernel_cpu_projection_at(pre, i as usize); } reveal(kernel_new_thread_fields);
    });
}

/// Thread publication with the caller's thread released projects to the unlocked staging thread paying one quota and
/// recording `staging_progress`, plus the new thread.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
)
    requires
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (post.cpu_op.view().view()[i as int] is User) == (pre.cpu_op.view().view()[i as int] is User),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let unlocked = old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thrd_mp.spec_index(thrd_ptr) });
            let staging = unlocked.spec_index(thrd_ptr);
            kernel_k_to_kernel_u(*post).thrd_mp == unlocked.insert(thrd_ptr, ThreadU {
                quota_4k: (staging.quota_4k as int - 1) as usize, syscall_progress: staging_progress, ..staging
            }).insert(new_thrd_ptr, kernel_k_to_kernel_u(*post).thrd_mp.spec_index(new_thrd_ptr))
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let unlocked = old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thrd_mp.spec_index(thrd_ptr) });
    let staging = unlocked.spec_index(thrd_ptr);
    reveal(kernel_new_thread_fields);
    assert_maps_equal!(post_u.thrd_mp, unlocked.insert(thrd_ptr, ThreadU {
        quota_4k: (staging.quota_4k as int - 1) as usize, syscall_progress: staging_progress, ..staging
    }).insert(new_thrd_ptr, post_u.thrd_mp.spec_index(new_thrd_ptr)), p => {
        if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); } thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, p);
    });
}

/// Thread publication with its initial endpoint released projects to that endpoint, unlocked, owning the new thread's
/// first descriptor; without one the endpoint map is unchanged.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
)
    requires
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> if edp_ptr == Some(p) { post.edp_mp.spec_index(p).locking_thread() is None } else { post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let unlocked = match edp_ptr {
                Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..old_u.edp_mp.spec_index(e) }),
                None => old_u.edp_mp,
            };
            match edp_ptr {
                Some(e) => kernel_k_to_kernel_u(*post).edp_mp == unlocked.insert(e, EndpointU {
                    owning_thrds: unlocked.spec_index(e).owning_thrds.insert((new_thrd_ptr, 0usize)), ..unlocked.spec_index(e)
                }),
                None => kernel_k_to_kernel_u(*post).edp_mp == unlocked,
            }
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    match edp_ptr {
        Some(e) => {
            let unlocked = old_u.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..old_u.edp_mp.spec_index(e) });
            assert_maps_equal!(post_u.edp_mp, unlocked.insert(e, EndpointU {
                owning_thrds: unlocked.spec_index(e).owning_thrds.insert((new_thrd_ptr, 0usize)), ..unlocked.spec_index(e)
            }), ptr => {
                if pre.edp_mp.dom().contains(ptr) { kernel_endpoint_projection_at(pre, ptr); } if post.edp_mp.dom().contains(ptr) { kernel_endpoint_projection_at(post, ptr); }
                reveal(kernel_new_thread_fields);
            });
        },
        None => { assert_maps_equal!(post_u.edp_mp, old_u.edp_mp, ptr => {
            if pre.edp_mp.dom().contains(ptr) { kernel_endpoint_projection_at(pre, ptr); } if post.edp_mp.dom().contains(ptr) { kernel_endpoint_projection_at(post, ptr); }
            reveal(kernel_new_thread_fields);
        }); },
    }
}

/// Thread publication projects to its container owning and scheduling the new thread; with a released source
/// container, that container and the new thread's container are both unlocked.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_container_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
    released_container: Option<RwLockContainerPtr>,
)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        released_container matches Some(source) ==> pre.ctn_mp.dom().contains(source),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> if released_container is Some && (p == ctn_ptr || released_container == Some(p)) { post.ctn_mp.spec_index(p).locking_thread() is None }
                else { post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let unlocked = match released_container {
                Some(source) => old_u.ctn_mp.insert(source, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[source] })
                    .insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
                None => old_u.ctn_mp,
            };
            kernel_k_to_kernel_u(*post).ctn_mp == unlocked.insert(ctn_ptr, ContainerU {
                owned_thrds: unlocked.spec_index(ctn_ptr).owned_thrds.insert(new_thrd_ptr),
                run_queues: unlocked.spec_index(ctn_ptr).run_queues.update(cpu_id as int, unlocked.spec_index(ctn_ptr).run_queues[cpu_id as int].push(new_thrd_ptr)),
                ..unlocked.spec_index(ctn_ptr)
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let unlocked = match released_container {
        Some(source) => old_u.ctn_mp.insert(source, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[source] })
            .insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
        None => old_u.ctn_mp,
    };
    let new_c = ContainerU {
        owned_thrds: unlocked.spec_index(ctn_ptr).owned_thrds.insert(new_thrd_ptr),
        run_queues: unlocked.spec_index(ctn_ptr).run_queues.update(cpu_id as int, unlocked.spec_index(ctn_ptr).run_queues[cpu_id as int].push(new_thrd_ptr)),
        ..unlocked.spec_index(ctn_ptr)
    };
    reveal(kernel_new_thread_fields);
    assert(post_u.ctn_mp[ctn_ptr] == new_c) by {
        kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr); container_scheduler_wf_container_at(post.ctn_mp, post.sched_mp, ctn_ptr);
    };
    assert_maps_equal!(post_u.ctn_mp, unlocked.insert(ctn_ptr, new_c), p => {
        if pre.ctn_mp.dom().contains(p) && p != ctn_ptr {
            kernel_container_projection_at(pre, p); kernel_container_projection_at(post, p); reveal(container_scheduler_wf);
        }
    });
}

/// Thread publication with its process released projects to that process recording the new thread; with a released
/// source process, both page tables and the process's iommu table are unlocked too and both page tables take their window
/// lock states from `post`.
pub proof fn kernel_new_thread_fields_and_unlocks_implies_u_process_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
    release_source_process: Option<RwLockProcessPtr>,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        release_source_process matches Some(source) ==> source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, edp_ptr, staging_progress),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == match release_source_process { Some(source) => source, None => prc_ptr },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if release_source_process is Some && (p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr || p == pre.prc_mp.spec_index(release_source_process->Some_0).view().pt_ptr)
                { post.pt_mp.spec_index(p).locking_thread() is None }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if release_source_process is Some && pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            let unlocked = match release_source_process {
                Some(source) => old_u.prc_mp.insert(source, ProcessU {
                    pt: Some(PageTableU {
                        lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks,
                        ..old_u.prc_mp[source].pt->Some_0
                    }), ..old_u.prc_mp[source]
                }).insert(prc_ptr, ProcessU {
                    lock_state: mode, pt: Some(PageTableU {
                        lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks,
                        ..old_u.prc_mp[prc_ptr].pt->Some_0
                    }),
                    it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                    ..old_u.prc_mp[prc_ptr]
                }),
                None => old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
            };
            let process = unlocked.spec_index(prc_ptr);
            kernel_k_to_kernel_u(*post).prc_mp == unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process })
        }),
{
    hide(Map::filter_keys); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let unlocked = match release_source_process {
        Some(source) => old_u.prc_mp.insert(source, ProcessU {
            pt: Some(PageTableU {
                lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks,
                ..old_u.prc_mp[source].pt->Some_0
            }), ..old_u.prc_mp[source]
        }).insert(prc_ptr, ProcessU {
            lock_state: mode, pt: Some(PageTableU {
                lock_state: mode, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks,
                ..old_u.prc_mp[prc_ptr].pt->Some_0
            }),
            it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
            ..old_u.prc_mp[prc_ptr]
        }),
        None => old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
    };
    let process = unlocked.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_new_thread_fields); reveal(kernel_pagetable_nonlock_fields_unchanged);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, prc_ptr);
        if let Some(source) = release_source_process {
            process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        }
    });
}

} // verus!
