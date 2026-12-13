use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
use super::syscall_new_process_spec::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn new_process_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, edp_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType, pcid: Pcid)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let base: usize = if with_iommu { 6 } else { 4 };
            let args_bad = range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - base) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range);
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let prc_ptr = thread.view().owning_prc;
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let ctn_ptr = thread.view().owning_ctn;
            let allocator = krnl.pcid_allc_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view();
            let free = PcidAllocator::free_pcids(allocator.ref_counters.view());
            let has_pcid = allocator.pcid_is_free(pcid);
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pt_ptr);
            let va_range = spec_va_range_4k(va, range);
            let live = !args_bad && cpu.view().view().state is Running && !cpu.being_killed();
            let unkilled = live && !process.being_killed() && !thread.being_killed();
            let endpoint_missing = edp_idx is Some && thread.view().edp_descriptors.spec_index(edp_idx->Some_0) is None;
            let funded = unkilled && has_pcid && !endpoint_missing && thread.view().quota_4k >= base + 3 * range;
            let mapped = table.kernel_l4_end() <= spec_v2l4index(va) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < range
                ==> table.mapping_4k().dom().contains(va_range.view().spec_index(j)) && table.mapping_4k().spec_index(va_range.view().spec_index(j)).present
                && !table.mapping_4k().spec_index(va_range.view().spec_index(j)).is_io;
            &&& live ==> cpu.view().view().current_thrd is Some && krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr)
            &&& unkilled ==> krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& funded ==> !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pt_ptr)
            &&& ret is CpuIdle ==> !args_bad && !live
            &&& ret is ErrorProcessKilled ==> live && process.being_killed()
            &&& ret is ErrorThreadKilled ==> live && !process.being_killed() && thread.being_killed()
            &&& ret is ErrorNoPcid ==> unkilled && free.is_empty()
            &&& ret is Error ==> args_bad || (unkilled && has_pcid && endpoint_missing) || (funded && !mapped)
            &&& ret is ErrorNoQuota ==> unkilled && has_pcid && !endpoint_missing && thread.view().quota_4k < base + 3 * range
            &&& ret is Success ==> funded && mapped
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is ErrorNoPcid || ret is Error || ret is ErrorNoQuota || ret is Success
        },
    ensures
        new_process_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range, edp_idx, with_iommu) == ret,
{
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0;
    let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
    let ctn_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
    assert(krnl.pcid_allc_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view().pcid_is_free(pcid)
        ==> PcidAllocator::free_pcids(krnl.pcid_allc_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view().ref_counters.view()).contains(pcid));
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr) { kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); }
    if !krnl.prc_mp.spec_index(prc_ptr).view().zombie && krnl.prc_mp.dom().contains(prc_ptr) && krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr) {
        kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr); kernel_process_projection_at(krnl, prc_ptr);
    }
}

/// The entry state's K facts give the enter precondition on its user view.
pub(super) proof fn new_process_enter_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    edp_ptr: Option<RwLockEndpointPtr>, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid, range: VaRange4k, edp_idx: Option<EndpointIdx>, with_iommu: bool,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let table = krnl.pt_mp.spec_index(pagetable_ptr);
            let base: usize = if with_iommu { 6 } else { 4 };
            &&& cpu.locking_thread() is None
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().owning_prc == prc_ptr
            &&& thread.view().owning_ctn == ctn_ptr
            &&& thread.view().quota_4k >= base + 3 * range.len
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr
            &&& krnl.pcid_allc_mp.spec_index(pcid_allc_ptr).view().pcid_is_free(pcid)
            &&& krnl.pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread() is None
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& process.locking_thread() is None
            &&& !process.being_killed()
            &&& !process.view().zombie
            &&& process.view().pt_ptr == pagetable_ptr
            &&& krnl.pt_mp.dom().contains(pagetable_ptr)
            &&& !(table.locking_thread() is Write)
            &&& table.view().higher.kernel_l4_end <= spec_v2l4index(range.start)
            &&& forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(range.view().spec_index(j))
                && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).present
                && !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).is_io
            &&& range.wf()
            &&& 0 < range.len <= (usize::MAX - base) / 3
            &&& edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0) && edp_ptr is Some && thread.view().edp_descriptors.spec_index(edp_idx->Some_0) == edp_ptr
            &&& edp_ptr is Some ==> krnl.edp_mp.dom().contains(edp_ptr->Some_0) && krnl.edp_mp.spec_index(edp_ptr->Some_0).locking_thread() is None
        },
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
    ensures
        new_process_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range, edp_idx, with_iommu),
{
    reveal(new_process_enter_step_pre); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    assert(PcidAllocator::free_pcids(krnl.pcid_allc_mp.spec_index(pcid_allc_ptr).view().ref_counters.view()).contains(pcid));
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, edp_ptr); kernel_l4_end_projection_at(krnl, pagetable_ptr); kernel_process_projection_at(krnl, prc_ptr);
    kernel_container_projection_at(krnl, ctn_ptr);
}

/// Acquiring the caller's context locks and the source windows over `range`, which turn `old_windows` into `windows`, and
/// recording the progress is the enter step on `pre`/`post`.
pub(super) proof fn new_process_enter_step_from_u(
    pre: KernelU, locked: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_ptr: Option<RwLockEndpointPtr>,
    range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, old_windows: Map<WindowVa, LockStateU>, windows: Map<WindowVa, LockStateU>,
)
    requires
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& thread.owning_prc == prc_ptr
            &&& (edp_idx is Some ==> edp_ptr is Some && thread.edp_descriptors[edp_idx->Some_0 as int] == edp_ptr)
            &&& (edp_idx is None ==> edp_ptr is None)
        },
        pre.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == old_windows,
        windows == pagetable_window_locks_after_locking_range(old_windows, range, cpu_id),
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            ctn_mp: pre.ctn_mp.insert(pre.thrd_mp[thrd_ptr].owning_ctn, ContainerU {
                pcid_allc_lock: LockStateU::WriteLocked { writer: cpu_id }, ..pre.ctn_mp[pre.thrd_mp[thrd_ptr].owning_ctn]
            }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id },
                pt: Some(PageTableU { lock_state: pre.prc_mp[prc_ptr].pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pre.prc_mp[prc_ptr].pt->Some_0 }),
                ..pre.prc_mp[prc_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            edp_mp: match edp_ptr {
                Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.edp_mp.spec_index(e) }),
                None => pre.edp_mp,
            },
            ..pre
        }),
        post == (KernelU {
            thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: None })),
                ..locked.thrd_mp[thrd_ptr]
            }),
            ..locked
        }),
    ensures
        new_process_enter_step(pre, post, cpu_id, range, regs, edp_idx, with_iommu),
{
    reveal(new_process_enter_step);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: None })),
        ..pre.thrd_mp.spec_index(thrd_ptr)
    }));
}

/// The write-held context's K facts give the publish precondition and the running thread's recorded call on the user view.
pub(super) proof fn new_process_publish_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), parent_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(parent_ptr).view().pt_ptr, TypedLockMode::Read),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == parent_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: None })),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        !krnl.prc_mp.spec_index(parent_ptr).view().zombie,
        krnl.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
    ensures
        new_process_publish_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    reveal(new_process_publish_step_pre); write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, parent_ptr, thrd_ptr, None); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    kernel_process_projection_at(krnl, parent_ptr);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), krnl.prc_mp.spec_index(parent_ptr).view().pt_ptr); kernel_pagetable_mappings_projection_at(krnl, parent_ptr);
    krnl.pcid_allc_mp.typed_lock_map_aligned_write_at(lctx.pcid_allocator_lock_map(), lctx.thread_id(), krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr); kernel_container_projection_at(krnl, ctn_ptr);
}

/// Publishing the staged child while releasing the parent is the publish step on `pre`/`post`.
pub(super) proof fn new_process_publish_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, pcid: Pcid,
)
    requires
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& thread.syscall_progress == Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: None }))
            &&& thread.owning_prc == parent_ptr
            &&& thread.owning_ctn == ctn_ptr
        },
        {
            let ancestors = pre.prc_mp[parent_ptr].uppertree_seq.push(parent_ptr);
            let empty_table = PageTableU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(), mapping_1g: Map::empty(),
                pt_window_locks: Map::empty(), pci_functions: Map::empty(),
            };
            let cost: usize = if with_iommu { 5 } else { 3 };
            let origin = Share4kOrigin::NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: Some(child_ptr) });
            let sharing = SyscallProgress::Share4k { source_range: range, target_range: range, shared: 0, directory: Map4kDirectory::None, origin };
            &&& pre.prc_mp.dom().contains(parent_ptr)
            &&& !pre.prc_mp.dom().contains(child_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& pre.thrd_mp[thrd_ptr].quota_4k >= cost
            &&& pre.ctn_mp[ctn_ptr].free_pcids.contains(pcid)
            &&& forall|p: Pcid| #![trigger pre.ctn_mp[ctn_ptr].free_pcids.contains(p)] pre.ctn_mp[ctn_ptr].free_pcids.contains(p) ==> pcid <= p
            &&& post.ctn_mp[ctn_ptr].free_pcids == pre.ctn_mp[ctn_ptr].free_pcids.remove(pcid)
            &&& post.prc_mp.dom() == pre.prc_mp.dom().insert(child_ptr)
            &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp[p]] pre.prc_mp.dom().contains(p) ==> post.prc_mp[p] == (ProcessU {
                lock_state: if p == parent_ptr { LockStateU::Unlocked } else { pre.prc_mp[p].lock_state },
                children: if p == parent_ptr { pre.prc_mp[p].children.push(child_ptr) } else { pre.prc_mp[p].children },
                subtree_set: if ancestors.contains(p) { pre.prc_mp[p].subtree_set.insert(child_ptr) } else { pre.prc_mp[p].subtree_set },
                ..pre.prc_mp[p]
            })
            &&& post.prc_mp[child_ptr] == (ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false, pt: Some(empty_table),
                it: if with_iommu { Some(empty_table) } else { None }, pcid, owning_ctn: ctn_ptr,
                quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent_ptr), children: Seq::empty(),
                depth: (pre.prc_mp[parent_ptr].depth + 1) as usize, uppertree_seq: ancestors,
                subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
            })
            &&& post == (KernelU {
                prc_mp: post.prc_mp,
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU {
                    owned_prcs: pre.ctn_mp[ctn_ptr].owned_prcs.insert(child_ptr),
                    free_pcids: post.ctn_mp[ctn_ptr].free_pcids, pcid_allc_lock: LockStateU::Unlocked, ..pre.ctn_mp[ctn_ptr]
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                    quota_4k: (pre.thrd_mp[thrd_ptr].quota_4k - cost) as usize, syscall_progress: Some(sharing), ..pre.thrd_mp[thrd_ptr]
                }),
                ..pre
            })
        },
    ensures
        new_process_publish_step(pre, post, cpu_id),
{ reveal(new_process_publish_step); }

/// The write-held context's K facts after the whole range is shared give the finish precondition and the running
/// thread's recorded child, registers, and endpoint on the user view.
pub(super) proof fn new_process_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, edp_ptr: Option<RwLockEndpointPtr>, edp_idx: EndpointIdx, regs: Registers, with_iommu: bool,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), child_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(parent_ptr).view().pt_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(child_ptr).view().pt_ptr, TypedLockMode::Write),
        krnl.prc_mp.spec_index(child_ptr).view().it_ptr matches Some(t) ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == parent_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { source_range, shared, origin, .. })
            && shared == source_range.len && origin == Share4kOrigin::NewProcess(NewProcessProgress {
                range: source_range, regs, edp_idx: if edp_ptr is Some { Some(edp_idx) } else { None }, with_iommu, child: Some(child_ptr),
            }),
        edp_ptr is Some ==> {
            &&& edp_idx_valid(edp_idx)
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == edp_ptr
            &&& krnl.edp_mp.dom().contains(edp_ptr->Some_0)
            &&& typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr->Some_0, TypedLockMode::Write)
        },
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.prc_mp.dom().contains(parent_ptr),
        !krnl.prc_mp.spec_index(parent_ptr).view().zombie,
        krnl.prc_mp.dom().contains(child_ptr),
        !krnl.prc_mp.spec_index(child_ptr).view().zombie,
        krnl.prc_mp.spec_index(child_ptr).view_rodata().view().owning_ctn == ctn_ptr,
    ensures
        new_process_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    reveal(new_process_exit_step_pre);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, child_ptr, thrd_ptr, edp_ptr); kernel_cpu_thread_projection_at(krnl, cpu_id, child_ptr, thrd_ptr, None);
    kernel_process_projection_at(krnl, child_ptr);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), krnl.prc_mp.spec_index(parent_ptr).view().pt_ptr); kernel_pagetable_mappings_projection_at(krnl, parent_ptr);
}

/// Creating the child's first thread while releasing every retained lock and the cpu's read hold on the parent's page table,
/// which turns the window maps `old_source_windows` and `old_child_windows` into `source_windows` and `child_windows`, is the
/// exit step on `pre`/`post`.
pub(super) proof fn new_process_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, new_thrd_ptr: RwLockThreadPtr, edp_ptr: Option<RwLockEndpointPtr>, regs: Registers,
    old_source_windows: Map<WindowVa, LockStateU>, source_windows: Map<WindowVa, LockStateU>, old_child_windows: Map<WindowVa, LockStateU>,
    child_windows: Map<WindowVa, LockStateU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let progress = thread.syscall_progress->Some_0;
            let record = progress->Share4k_origin->NewProcess_0;
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& thread.syscall_progress is Some
            &&& progress is Share4k
            &&& progress->Share4k_origin is NewProcess
            &&& record.child == Some(child_ptr)
            &&& record.regs == regs
            &&& thread.owning_prc == parent_ptr
            &&& thread.owning_ctn == ctn_ptr
            &&& (record.edp_idx is Some ==> thread.edp_descriptors[record.edp_idx->Some_0 as int] == edp_ptr)
            &&& (record.edp_idx is None ==> edp_ptr is None)
        },
        post.prc_mp.spec_index(child_ptr).owned_thrds.last() == new_thrd_ptr,
        post.prc_mp[parent_ptr].pt->Some_0.lock_state == pre.prc_mp[parent_ptr].pt->Some_0.lock_state.without_reader(cpu_id),
        pre.prc_mp[parent_ptr].pt->Some_0.pt_window_locks == old_source_windows,
        pre.prc_mp[child_ptr].pt->Some_0.pt_window_locks == old_child_windows,
        source_windows == pagetable_window_locks_after_unlocking_range(old_source_windows, pre.thrd_mp[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewProcess_0.range),
        child_windows == pagetable_window_locks_after_unlocking_range(old_child_windows, pre.thrd_mp[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewProcess_0.range),
        kernel_u_new_thread_changed(KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(pre.cpu_arr[cpu_id as int].state), ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(parent_ptr, ProcessU {
                pt: Some(PageTableU {
                    lock_state: post.prc_mp[parent_ptr].pt->Some_0.lock_state, pt_window_locks: source_windows, ..pre.prc_mp[parent_ptr].pt->Some_0
                }), ..pre.prc_mp[parent_ptr]
            }).insert(child_ptr, ProcessU {
                lock_state: LockStateU::Unlocked,
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, pt_window_locks: child_windows, ..pre.prc_mp[child_ptr].pt->Some_0 }),
                it: match pre.prc_mp[child_ptr].it { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None },
                ..pre.prc_mp[child_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            edp_mp: match edp_ptr {
                Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.edp_mp.spec_index(e) }),
                None => pre.edp_mp,
            },
            ..pre
        }, post, child_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, regs, edp_ptr, None),
    ensures
        new_process_exit_step(pre, post, cpu_id),
{ reveal(new_process_exit_step); }

/// The one step pushed since `before` is the partial trace after entering.
pub(super) proof fn new_process_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        new_process_enter_step_pre(pre, cpu_id, range, edp_idx, with_iommu),
        new_process_enter_step(pre, post, cpu_id, range, regs, edp_idx, with_iommu),
    ensures
        new_process_trace_after_enter(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, range, regs, edp_idx, with_iommu),
{ reveal(new_process_trace_after_enter); }

/// The publish step pushed after the partial trace that starts at `start` is the partial trace after publishing.
pub(super) proof fn new_process_trace_publish_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, edp_idx, with_iommu),
        steps.view() == before.push(steps.view().last()),
        new_process_publish_step_pre(steps.view().last().old_u, cpu_id),
        new_process_publish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        new_process_trace_after_publish(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, regs, edp_idx, with_iommu),
{
    reveal(new_process_trace_after_enter); reveal(new_process_trace_after_publish);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).take(1), before.subrange(start, before.len() as int));
}

/// The share steps pushed after the partial trace that starts at `start` give the partial trace after sharing.
pub(super) proof fn new_process_trace_share_steps(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_trace_after_publish(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, edp_idx, with_iommu),
        before.len() + range.len <= steps.view().len() <= before.len() + 4 * range.len,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> share_4k_middle_step(steps.view()[j], cpu_id),
    ensures
        new_process_trace_after_share(steps.view(), start, pre, cpu_id, range, regs, edp_idx, with_iommu),
{
    reveal(new_process_trace_after_publish); reveal(new_process_trace_after_share);
    assert_seqs_equal!(steps.view().subrange(start, start + 2), before.subrange(start, before.len() as int));
}

/// The exit step pushed after the shared partial trace that starts at `start` completes the commit trace.
pub(super) proof fn new_process_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_trace_after_share(before, start, pre, cpu_id, range, regs, edp_idx, with_iommu),
        steps.view() == before.push(steps.view().last()),
        new_process_exit_step_pre(steps.view().last().old_u, cpu_id),
        new_process_exit_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        new_process_commit_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, regs, edp_idx, with_iommu),
{
    reveal(new_process_trace_after_share); reveal(new_process_commit_trace);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).drop_last(), before.subrange(start, before.len() as int));
    assert_seqs_equal!(before.subrange(start, before.len() as int).subrange(0, 2), before.subrange(start, start + 2));
}

/// A rejected call records no step.
pub(super) proof fn new_process_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is SuccessPairUsize || ret is SuccessThreeUsize),
    ensures
        new_process_syscall_trace(trace, pre, pre, cpu_id, va, range, regs, edp_idx, with_iommu, ret),
{ reveal(new_process_syscall_trace); }

/// A complete commit trace ending in `post` is the successful syscall trace.
pub(super) proof fn new_process_syscall_trace_from_commit(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, edp_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType)
    requires
        trace.len() > 0,
        new_process_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, range), regs, edp_idx, with_iommu),
        trace.last().new_u == post,
        ret is SuccessPairUsize || ret is SuccessThreeUsize,
    ensures
        new_process_syscall_trace(trace, pre, post, cpu_id, va, range, regs, edp_idx, with_iommu, ret),
{ reveal(new_process_syscall_trace); }
} // verus!
