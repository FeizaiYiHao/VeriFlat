use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
use super::syscall_new_process_share_pcid_spec::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
verus! {
/// Projects the completed shared-PCID call and its own allocator-preserving steps.
pub(super) proof fn new_process_share_pcid_syscall_spec_from_k(pre: &KernelK, post: &KernelK,
    trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        new_process_share_pcid_syscall_trace(trace, kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, va, range, regs, None, false, ret),
        (ret is SuccessPairUsize) == (new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*pre), cpu_id, va, range, None, false) is Success),
        !(ret is SuccessPairUsize) ==> ret == new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*pre), cpu_id, va, range, None, false),
        ret is SuccessPairUsize ==> {
            let t = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
            let parent = pre.thrd_mp.spec_index(t).view().owning_proc;
            &&& pre.thrd_mp.dom().contains(t)
            &&& pre.prc_mp.dom().contains(parent)
            &&& post.prc_mp.dom().contains(ret->SuccessPairUsize_value1)
            &&& post.prc_mp.spec_index(ret->SuccessPairUsize_value1).view_rodata().view().pcid == pre.prc_mp.spec_index(parent).view_rodata().view().pcid
        },
    ensures new_process_share_pcid_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, regs, ret),
{
    assert(ret is SuccessPairUsize ==> kernel_k_to_kernel_u(*post).process_map.dom().contains(ret->SuccessPairUsize_value1)
        && kernel_k_to_kernel_u(*post).process_map[ret->SuccessPairUsize_value1].pcid == kernel_k_to_kernel_u(*pre).process_map[kernel_k_to_kernel_u(*pre).thread_map[kernel_k_to_kernel_u(*pre).cpu_array[cpu_id as int].current_thread->Some_0].owning_proc].pcid) by {
        if ret is SuccessPairUsize {
            let t = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
            kernel_cpu_projection_at(pre, cpu_id);
            kernel_thread_projection_at(pre, t);
            kernel_process_projection_at(pre, pre.thrd_mp.spec_index(t).view().owning_proc);
            kernel_process_projection_at(post, ret->SuccessPairUsize_value1);
        }
    };
    reveal(new_process_share_pcid_syscall_trace);
    reveal(new_process_share_pcid_commit_trace);
}

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn new_process_share_pcid_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, ep_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let base: usize = if with_iommu { 6 } else { 4 };
            let args_bad = range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - base) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range);
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let prc_ptr = thread.view().owning_proc;
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let ctn_ptr = thread.view().owning_container;
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pagetable);
            let va_range = spec_va_range_4k(va, range);
            let live = !args_bad && cpu.view().view().state is Running && !cpu.being_killed();
            let unkilled = live && !process.being_killed() && !thread.being_killed();
            let endpoint_missing = ep_idx is Some && thread.view().endpoint_descriptors.spec_index(ep_idx->Some_0) is None;
            let funded = unkilled && !endpoint_missing && thread.view().quota_4k >= base + 3 * range;
            let mapped = table.kernel_l4_end() <= spec_v2l4index(va) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < range
                ==> table.mapping_4k().dom().contains(va_range.view().spec_index(j)) && table.mapping_4k().spec_index(va_range.view().spec_index(j)).present
                && !table.mapping_4k().spec_index(va_range.view().spec_index(j)).is_io;
            &&& live ==> cpu.view().view().current_thread is Some && krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr)
            &&& unkilled ==> krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& funded ==> !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pagetable)
            &&& ret is CpuIdle ==> !args_bad && !live
            &&& ret is ErrorProcessKilled ==> live && process.being_killed()
            &&& ret is ErrorThreadKilled ==> live && !process.being_killed() && thread.being_killed()
            &&& !(ret is ErrorNoPcid)
            &&& ret is Error ==> args_bad || (unkilled && endpoint_missing) || (funded && !mapped)
            &&& ret is ErrorNoQuota ==> unkilled && !endpoint_missing && thread.view().quota_4k < base + 3 * range
            &&& ret is Success ==> funded && mapped
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is ErrorNoPcid || ret is Error || ret is ErrorNoQuota || ret is Success
        },
    ensures
        new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range, ep_idx, with_iommu) == ret,
{
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc;
    let ctn_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container;
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(krnl, ctn_ptr); }
    if krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr) { kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); }
    if !krnl.prc_mp.spec_index(prc_ptr).view().zombie && krnl.prc_mp.dom().contains(prc_ptr) && krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(prc_ptr).view().pagetable) {
        kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(prc_ptr).view().pagetable); kernel_process_projection_at(krnl, prc_ptr);
    }
}

/// The entry state's K facts give the enter precondition on its user view.
pub(super) proof fn new_process_share_pcid_enter_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    ep_ptr: Option<RwLockEndpointPtr>, pcid_allc_ptr: RwLockPcidAllocatorPtr, range: VaRange4K, ep_idx: Option<EndpointIdx>, with_iommu: bool,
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
            &&& cpu.view().view().current_thread == Some(thrd_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().owning_proc == prc_ptr
            &&& thread.view().owning_container == ctn_ptr
            &&& thread.view().quota_4k >= base + 3 * range.len
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allocator == pcid_allc_ptr
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& process.locking_thread() is None
            &&& !process.being_killed()
            &&& !process.view().zombie
            &&& process.view().pagetable == pagetable_ptr
            &&& krnl.pt_mp.dom().contains(pagetable_ptr)
            &&& !(table.locking_thread() is Write)
            &&& table.view().higher.kernel_l4_end <= spec_v2l4index(range.start)
            &&& forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(range.view().spec_index(j))
                && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).present
                && !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).is_io
            &&& range.wf()
            &&& 0 < range.len <= (usize::MAX - base) / 3
            &&& ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0) && ep_ptr is Some && thread.view().endpoint_descriptors.spec_index(ep_idx->Some_0) == ep_ptr
            &&& ep_ptr is Some ==> krnl.ep_mp.dom().contains(ep_ptr->Some_0) && krnl.ep_mp.spec_index(ep_ptr->Some_0).locking_thread() is None
        },
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, range),
    ensures
        new_process_share_pcid_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range, ep_idx, with_iommu),
{
    reveal(new_process_share_pcid_enter_step_pre); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, ep_ptr); kernel_l4_end_projection_at(krnl, pagetable_ptr); kernel_process_projection_at(krnl, prc_ptr);
    kernel_container_projection_at(krnl, ctn_ptr);
}

/// Acquiring the caller's context locks and the source windows over `range`, which turn `old_windows` into `windows`, taking
/// the parent's PCID `pcid`, and recording the progress is the enter step on `pre`/`post`.
pub(super) proof fn new_process_share_pcid_enter_step_from_k(
    pre_k: &KernelK, locked: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ep_ptr: Option<RwLockEndpointPtr>,
    range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool, old_windows: Map<WindowVa, LockStateU>, windows: Map<WindowVa, LockStateU>,
    pcid: Pcid,
)
    requires
        pre_k.prc_mp.dom().contains(prc_ptr),
        pcid == pre_k.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid,
        {
            let thread = kernel_k_to_kernel_u(*pre_k).thread_map.spec_index(thrd_ptr);
            &&& kernel_k_to_kernel_u(*pre_k).cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& thread.owning_proc == prc_ptr
            &&& (ep_idx is Some ==> ep_ptr is Some && thread.endpoint_descriptors[ep_idx->Some_0 as int] == ep_ptr)
            &&& (ep_idx is None ==> ep_ptr is None)
        },
        kernel_k_to_kernel_u(*pre_k).process_map[prc_ptr].pagetable->Some_0.pagetable_window_locks == old_windows,
        windows == pagetable_window_locks_after_locking_range(old_windows, range, cpu_id),
        locked == (KernelU {
            cpu_array: kernel_k_to_kernel_u(*pre_k).cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..kernel_k_to_kernel_u(*pre_k).cpu_array[cpu_id as int] }),
            process_map: kernel_k_to_kernel_u(*pre_k).process_map.insert(prc_ptr, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id },
                pagetable: Some(PageTableU { lock_state: kernel_k_to_kernel_u(*pre_k).process_map[prc_ptr].pagetable->Some_0.lock_state.with_reader(cpu_id), pagetable_window_locks: windows, ..kernel_k_to_kernel_u(*pre_k).process_map[prc_ptr].pagetable->Some_0 }),
                ..kernel_k_to_kernel_u(*pre_k).process_map[prc_ptr]
            }),
            thread_map: kernel_k_to_kernel_u(*pre_k).thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*pre_k).thread_map.spec_index(thrd_ptr) }),
            endpoint_map: match ep_ptr {
                Some(e) => kernel_k_to_kernel_u(*pre_k).endpoint_map.insert(e, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*pre_k).endpoint_map.spec_index(e) }),
                None => kernel_k_to_kernel_u(*pre_k).endpoint_map,
            },
            ..kernel_k_to_kernel_u(*pre_k)
        }),
        post == (KernelU {
            thread_map: locked.thread_map.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, endpoint_index: ep_idx, with_iommu, pcid, child: None })),
                ..locked.thread_map[thrd_ptr]
            }),
            ..locked
        }),
    ensures
        new_process_share_pcid_enter_step(kernel_k_to_kernel_u(*pre_k), post, cpu_id, range, regs, ep_idx, with_iommu),
{
    kernel_process_projection_at(pre_k, prc_ptr);
    reveal(new_process_share_pcid_enter_step);
    assert_maps_equal!(post.thread_map, kernel_k_to_kernel_u(*pre_k).thread_map.insert(thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, endpoint_index: ep_idx, with_iommu, pcid, child: None })),
        ..kernel_k_to_kernel_u(*pre_k).thread_map.spec_index(thrd_ptr)
    }));
}

/// Publishing the staged child while releasing the parent is the publish step on `pre`/`post`.
pub(super) proof fn new_process_share_pcid_publish_step_from_k(
    pre_k: &KernelK, post: KernelU, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool, pcid: Pcid,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre_k.cpu_arr.spec_index(cpu_id).view();
            let thread = pre_k.thrd_mp.spec_index(thrd_ptr);
            let parent = pre_k.prc_mp.spec_index(parent_ptr);
            &&& cpu.locking_thread() is Write
            &&& cpu.view().view().current_thread == Some(thrd_ptr)
            &&& pre_k.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is Write
            &&& thread.view().syscall_progress.view() is Some
            &&& thread.view().syscall_progress.view()->Some_0 is NewProcess
            &&& pre_k.ctn_mp.dom().contains(thread.view().owning_container)
            &&& pre_k.prc_mp.dom().contains(parent_ptr)
            &&& thread.view().owning_proc == parent_ptr
            &&& parent.locking_thread() is Write
            &&& parent.view_rodata().view().depth < usize::MAX
            &&& !parent.view().zombie
            &&& pre_k.pt_mp.dom().contains(parent.view().pagetable)
            &&& pre_k.pt_mp.spec_index(parent.view().pagetable).locking_thread() is Read
        },
        {
            let thread = kernel_k_to_kernel_u(*pre_k).thread_map.spec_index(thrd_ptr);
            &&& kernel_k_to_kernel_u(*pre_k).cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& thread.syscall_progress == Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, endpoint_index: ep_idx, with_iommu, pcid, child: None }))
            &&& thread.owning_proc == parent_ptr
            &&& thread.owning_container == ctn_ptr
        },
        {
            let ancestors = kernel_k_to_kernel_u(*pre_k).process_map[parent_ptr].uppertree_seq.push(parent_ptr);
            let empty_table = PageTableU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(), mapping_1g: Map::empty(),
                pagetable_window_locks: Map::empty(), pci_functions: Map::empty(),
            };
            let cost: usize = if with_iommu { 5 } else { 3 };
            let origin = Share4kOrigin::NewProcess(NewProcessProgress { range, regs, endpoint_index: ep_idx, with_iommu, pcid, child: Some(child_ptr) });
            let sharing = SyscallProgress::Share4k { source_range: range, target_range: range, shared: 0, directory: Mmap4kDirectory::None, origin };
            &&& kernel_k_to_kernel_u(*pre_k).process_map.dom().contains(parent_ptr)
            &&& !kernel_k_to_kernel_u(*pre_k).process_map.dom().contains(child_ptr)
            &&& kernel_k_to_kernel_u(*pre_k).thread_map.dom().contains(thrd_ptr)
            &&& kernel_k_to_kernel_u(*pre_k).container_map.dom().contains(ctn_ptr)
            &&& kernel_k_to_kernel_u(*pre_k).thread_map[thrd_ptr].quota_4k >= cost
            &&& post.process_map.dom() == kernel_k_to_kernel_u(*pre_k).process_map.dom().insert(child_ptr)
            &&& forall|p: RwLockProcessPtr| #![trigger post.process_map[p]] kernel_k_to_kernel_u(*pre_k).process_map.dom().contains(p) ==> post.process_map[p] == (ProcessU {
                lock_state: if p == parent_ptr { LockStateU::Unlocked } else { kernel_k_to_kernel_u(*pre_k).process_map[p].lock_state },
                children: if p == parent_ptr { kernel_k_to_kernel_u(*pre_k).process_map[p].children.push(child_ptr) } else { kernel_k_to_kernel_u(*pre_k).process_map[p].children },
                subtree_set: if ancestors.contains(p) { kernel_k_to_kernel_u(*pre_k).process_map[p].subtree_set.insert(child_ptr) } else { kernel_k_to_kernel_u(*pre_k).process_map[p].subtree_set },
                ..kernel_k_to_kernel_u(*pre_k).process_map[p]
            })
            &&& post.process_map[child_ptr] == (ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false, pagetable: Some(empty_table),
                iommu_table: if with_iommu { Some(empty_table) } else { None }, pcid, owning_container: ctn_ptr,
                quota_4k: 0, quota_2m: 0, quota_1g: 0, parent: Some(parent_ptr), children: Seq::empty(),
                depth: (kernel_k_to_kernel_u(*pre_k).process_map[parent_ptr].depth + 1) as usize, uppertree_seq: ancestors,
                subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
            })
            &&& post == (KernelU {
                process_map: post.process_map,
                container_map: kernel_k_to_kernel_u(*pre_k).container_map.insert(ctn_ptr, ContainerU { owned_processes: kernel_k_to_kernel_u(*pre_k).container_map[ctn_ptr].owned_processes.insert(child_ptr), ..kernel_k_to_kernel_u(*pre_k).container_map[ctn_ptr] }),
                thread_map: kernel_k_to_kernel_u(*pre_k).thread_map.insert(thrd_ptr, ThreadU {
                    quota_4k: (kernel_k_to_kernel_u(*pre_k).thread_map[thrd_ptr].quota_4k - cost) as usize, syscall_progress: Some(sharing), ..kernel_k_to_kernel_u(*pre_k).thread_map[thrd_ptr]
                }),
                ..kernel_k_to_kernel_u(*pre_k)
            })
        },
    ensures
        new_process_share_pcid_publish_step_pre(kernel_k_to_kernel_u(*pre_k), cpu_id),
        new_process_share_pcid_publish_step(kernel_k_to_kernel_u(*pre_k), post, cpu_id),
{
    kernel_cpu_projection_at(pre_k, cpu_id); kernel_thread_projection_at(pre_k, thrd_ptr);
    kernel_process_projection_at(pre_k, parent_ptr); kernel_pagetable_mappings_projection_at(pre_k, parent_ptr);
    kernel_container_projection_at(pre_k, pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_container);
    reveal(new_process_share_pcid_publish_step_pre); reveal(new_process_share_pcid_publish_step);
}

/// The write-held context's K facts after the whole range is shared give the finish precondition and the running
/// thread's recorded child, registers, and endpoint on the user view.
pub(super) proof fn new_process_share_pcid_finish_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, ep_ptr: Option<RwLockEndpointPtr>, ep_idx: EndpointIdx, regs: Registers, with_iommu: bool, pcid: Pcid,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), child_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(parent_ptr).view().pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), krnl.prc_mp.spec_index(child_ptr).view().pagetable, TypedLockMode::Write),
        krnl.prc_mp.spec_index(child_ptr).view().iommu_table matches Some(t) ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), t, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == parent_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { source_range, shared, origin, .. })
            && shared == source_range.len && origin == Share4kOrigin::NewProcess(NewProcessProgress {
                range: source_range, regs, endpoint_index: if ep_ptr is Some { Some(ep_idx) } else { None }, with_iommu, pcid, child: Some(child_ptr),
            }),
        ep_ptr is Some ==> {
            &&& edp_idx_valid(ep_idx)
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(ep_idx) == ep_ptr
            &&& krnl.ep_mp.dom().contains(ep_ptr->Some_0)
            &&& typed_lock_map_contains_mode(lctx.endpoint_lock_map(), ep_ptr->Some_0, TypedLockMode::Write)
        },
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.prc_mp.dom().contains(parent_ptr),
        !krnl.prc_mp.spec_index(parent_ptr).view().zombie,
        krnl.prc_mp.dom().contains(child_ptr),
        !krnl.prc_mp.spec_index(child_ptr).view().zombie,
        krnl.prc_mp.spec_index(child_ptr).view_rodata().view().owning_container == ctn_ptr,
    ensures
        new_process_share_pcid_finish_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    reveal(new_process_share_pcid_finish_step_pre);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, child_ptr, thrd_ptr, ep_ptr); kernel_cpu_thread_projection_at(krnl, cpu_id, child_ptr, thrd_ptr, None);
    kernel_process_projection_at(krnl, child_ptr);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), krnl.prc_mp.spec_index(parent_ptr).view().pagetable); kernel_pagetable_mappings_projection_at(krnl, parent_ptr);
}

/// Creating the child's first thread while releasing every retained lock and the cpu's read hold on the parent's page table,
/// which turns the window maps `old_source_windows` and `old_child_windows` into `source_windows` and `child_windows`, is the
/// finish step on `pre`/`post`.
pub(super) proof fn new_process_share_pcid_finish_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, new_thrd_ptr: RwLockThreadPtr, ep_ptr: Option<RwLockEndpointPtr>, regs: Registers,
    old_source_windows: Map<WindowVa, LockStateU>, source_windows: Map<WindowVa, LockStateU>, old_child_windows: Map<WindowVa, LockStateU>,
    child_windows: Map<WindowVa, LockStateU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre.cpu_array[cpu_id as int];
            let thread = pre.thread_map.spec_index(thrd_ptr);
            let progress = thread.syscall_progress->Some_0;
            let record = progress->Share4k_origin->NewProcess_0;
            &&& cpu.current_thread == Some(thrd_ptr)
            &&& thread.syscall_progress is Some
            &&& progress is Share4k
            &&& progress->Share4k_origin is NewProcess
            &&& record.child == Some(child_ptr)
            &&& record.regs == regs
            &&& thread.owning_proc == parent_ptr
            &&& thread.owning_container == ctn_ptr
            &&& (record.endpoint_index is Some ==> thread.endpoint_descriptors[record.endpoint_index->Some_0 as int] == ep_ptr)
            &&& (record.endpoint_index is None ==> ep_ptr is None)
        },
        post.process_map.spec_index(child_ptr).owned_threads.last() == new_thrd_ptr,
        post.process_map[parent_ptr].pagetable->Some_0.lock_state == pre.process_map[parent_ptr].pagetable->Some_0.lock_state.without_reader(cpu_id),
        pre.process_map[parent_ptr].pagetable->Some_0.pagetable_window_locks == old_source_windows,
        pre.process_map[child_ptr].pagetable->Some_0.pagetable_window_locks == old_child_windows,
        source_windows == pagetable_window_locks_after_unlocking_range(old_source_windows, pre.thread_map[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewProcess_0.range),
        child_windows == pagetable_window_locks_after_unlocking_range(old_child_windows, pre.thread_map[thrd_ptr].syscall_progress->Some_0->Share4k_origin->NewProcess_0.range),
        kernel_u_new_thread_changed(KernelU {
            cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(pre.cpu_array[cpu_id as int].state), ..pre.cpu_array[cpu_id as int] }),
            process_map: pre.process_map.insert(parent_ptr, ProcessU {
                pagetable: Some(PageTableU {
                    lock_state: post.process_map[parent_ptr].pagetable->Some_0.lock_state, pagetable_window_locks: source_windows, ..pre.process_map[parent_ptr].pagetable->Some_0
                }), ..pre.process_map[parent_ptr]
            }).insert(child_ptr, ProcessU {
                lock_state: LockStateU::Unlocked,
                pagetable: Some(PageTableU { lock_state: LockStateU::Unlocked, pagetable_window_locks: child_windows, ..pre.process_map[child_ptr].pagetable->Some_0 }),
                iommu_table: match pre.process_map[child_ptr].iommu_table { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None },
                ..pre.process_map[child_ptr]
            }),
            thread_map: pre.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thread_map.spec_index(thrd_ptr) }),
            endpoint_map: match ep_ptr {
                Some(e) => pre.endpoint_map.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.endpoint_map.spec_index(e) }),
                None => pre.endpoint_map,
            },
            ..pre
        }, post, child_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, regs, ep_ptr, None),
    ensures
        new_process_share_pcid_finish_step(pre, post, cpu_id),
{ reveal(new_process_share_pcid_finish_step); }

/// The one step pushed since `before` is the partial trace after entering.
pub(super) proof fn new_process_share_pcid_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        new_process_share_pcid_enter_step_pre(pre, cpu_id, range, ep_idx, with_iommu),
        new_process_share_pcid_enter_step(pre, post, cpu_id, range, regs, ep_idx, with_iommu),
    ensures
        new_process_share_pcid_trace_after_enter(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, range, regs, ep_idx, with_iommu),
{ reveal(new_process_share_pcid_trace_after_enter); reveal(new_process_share_pcid_enter_step); }

/// The publish step pushed after the partial trace that starts at `start` is the partial trace after publishing.
pub(super) proof fn new_process_share_pcid_trace_publish_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_share_pcid_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, ep_idx, with_iommu),
        steps.view() == before.push(steps.view().last()),
        new_process_share_pcid_publish_step_pre(steps.view().last().old_u, cpu_id),
        new_process_share_pcid_publish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        new_process_share_pcid_trace_after_publish(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, regs, ep_idx, with_iommu),
{
    reveal(new_process_share_pcid_trace_after_enter); reveal(new_process_share_pcid_trace_after_publish); reveal(new_process_share_pcid_publish_step);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).take(1), before.subrange(start, before.len() as int));
}

/// The share steps pushed after the partial trace that starts at `start` give the partial trace after sharing.
pub(super) proof fn new_process_share_pcid_trace_share_steps(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_share_pcid_trace_after_publish(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, ep_idx, with_iommu),
        before.len() + range.len <= steps.view().len(),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> share_4k_range_step(steps.view()[j], cpu_id),
    ensures
        new_process_share_pcid_trace_after_share(steps.view(), start, pre, cpu_id, range, regs, ep_idx, with_iommu),
{
    reveal(new_process_share_pcid_trace_after_publish); reveal(new_process_share_pcid_trace_after_share);
    reveal(share_4k_range_step); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at);
    assert_seqs_equal!(steps.view().subrange(start, start + 2), before.subrange(start, before.len() as int));
}

/// The finish step pushed after the shared partial trace that starts at `start` completes the commit trace.
pub(super) proof fn new_process_share_pcid_trace_finish_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool)
    requires
        0 <= start <= before.len(),
        new_process_share_pcid_trace_after_share(before, start, pre, cpu_id, range, regs, ep_idx, with_iommu),
        steps.view() == before.push(steps.view().last()),
        new_process_share_pcid_finish_step_pre(steps.view().last().old_u, cpu_id),
        new_process_share_pcid_finish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        new_process_share_pcid_commit_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, regs, ep_idx, with_iommu),
{
    reveal(new_process_share_pcid_trace_after_share); reveal(new_process_share_pcid_commit_trace); reveal(new_process_share_pcid_finish_step); reveal(kernel_u_new_thread_changed);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).drop_last(), before.subrange(start, before.len() as int));
    assert_seqs_equal!(before.subrange(start, before.len() as int).subrange(0, 2), before.subrange(start, start + 2));
}

/// A rejected call records no step.
pub(super) proof fn new_process_share_pcid_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is SuccessPairUsize || ret is SuccessThreeUsize),
    ensures
        new_process_share_pcid_syscall_trace(trace, pre, pre, cpu_id, va, range, regs, ep_idx, with_iommu, ret),
{ reveal(new_process_share_pcid_syscall_trace); }

/// A complete commit trace ending in `post` is the successful syscall trace.
pub(super) proof fn new_process_share_pcid_syscall_trace_from_commit(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool, ret: RetValueType)
    requires
        trace.len() > 0,
        new_process_share_pcid_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, range), regs, ep_idx, with_iommu),
        trace.last().new_u == post,
        ret is SuccessPairUsize || ret is SuccessThreeUsize,
    ensures
        new_process_share_pcid_syscall_trace(trace, pre, post, cpu_id, va, range, regs, ep_idx, with_iommu, ret),
{ reveal(new_process_share_pcid_syscall_trace); }
} // verus!
