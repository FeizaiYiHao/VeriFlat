use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::unmap_caller_4k_spec::*;

verus! {
/// While the caller write-holds its cpu, which keeps its `entry` operation state and trap-frame slot, its held non-dangling
/// running thread and that thread's held non-dangling recorded caller `caller_ptr` keep their `entry` objects, and the page table
/// of the recorded caller's process, held in either mode, keeps its `entry` payload up to the table stale-CPU record (and, while
/// write-held, its lock owner and mappings), the running thread, the recorded caller, its process, and container `ctn_ptr`
/// project in `snap_u`, which `krnl` extends by a TLB update and a read hold on the cpu set of that container, as each TLB-flush
/// step of the caller unmap requires; a process or container that `held` write-locks keeps its lock.
pub proof fn caller_process_tlb_flush_step_pre_from_k(
    krnl: &KernelK, entry: &KernelK, lctx: &LocalContext, held: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
    snap_u: KernelU, ctn_ptr: RwLockContainerPtr,
)
    requires
        lctx.cpu_id() == cpu_id, ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        snap_u.ctn_mp.dom().contains(ctn_ptr),
        kernel_k_to_kernel_u(*krnl) == (KernelU {
            cpu_tlb: cpu_tlb_to_u(*krnl),
            ctn_mp: snap_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: snap_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..snap_u.ctn_mp[ctn_ptr] }),
            ..snap_u
        }),
        krnl.inv(),
        entry.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_maps_unchanged(held, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.dom().contains(thrd_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(thrd_ptr)),
        entry.thrd_mp.dom().contains(caller_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(caller_ptr)),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().pt_ptr == pagetable,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().zombie,
        held.pagetable_lock_map().dom().contains(pagetable),
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int],
        !(krnl.cpu_op.view().view()[cpu_id as int] is User),
        entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> krnl.cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id],
        krnl.cpu_fp.view().view().spec_index(cpu_id as int) == entry.cpu_fp.view().view().spec_index(cpu_id as int),
        held_threads_unchanged(entry.thrd_mp, krnl.thrd_mp, held),
        held_processes_unchanged(entry.prc_mp, krnl.prc_mp, held),
        krnl.pt_mp.dom().contains(pagetable),
        krnl.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: krnl.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry.pt_mp.spec_index(pagetable).view().higher }),
        typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> {
            &&& krnl.pt_mp.spec_index(pagetable).locking_thread() == entry.pt_mp.spec_index(pagetable).locking_thread()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_4k()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_2m()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_1g()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).lower.pt_window_locks
            &&& krnl.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == entry.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
        },
    ensures
        ({
            let u = snap_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& u.thrd_mp.dom().contains(caller_ptr)
            &&& u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(held.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].lock_state == entry_u.prc_mp[prc_ptr].lock_state
            &&& u.prc_mp[prc_ptr].pt is Some
            &&& !(u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].pt == entry_u.prc_mp[prc_ptr].pt
            &&& u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& u.ctn_mp.dom().contains(ctn_ptr)
            &&& typed_lock_map_contains_mode(held.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& u.kernel_l4_end == entry_u.kernel_l4_end
        }),
{
    let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
    process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, caller_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
    process_pagetable_wf_process_at(entry.prc_mp, entry.pt_mp, prc_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, caller_ptr, None);
    kernel_thread_projection_at(krnl, thrd_ptr); kernel_thread_projection_at(entry, thrd_ptr);
    cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_thread_at(entry.thrd_mp, entry.cpu_arr, thrd_ptr);
    cpu_trap_frame_wf_at(entry.cpu_trap_frame.view().view(), entry.cpu_arr, cpu_id);
    kernel_process_projection_at(krnl, prc_ptr); kernel_process_projection_at(entry, prc_ptr);
    kernel_l4_end_projection_at(krnl, pagetable); kernel_l4_end_projection_at(entry, pagetable);
    if typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
}

/// A step from the projection of `snap`, which no cpu write-holds the cpu set of the container `ctn_ptr` in, that takes or keeps
/// this cpu's read hold on that cpu set of the running thread that `entry` projects at `thrd_ptr`, and clears at most the TLB of
/// `pcid`, the PCID of the process of that thread's recorded caller `caller_ptr`, is a TLB-flush step of the caller unmap.
pub proof fn caller_process_tlb_flush_step_from_k(entry: &KernelK, snap: &KernelK, old_u: KernelU, new_u: KernelU, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid: Pcid)
    requires
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view_rodata().view().pcid == pcid,
        old_u.cpu_arr[local_cpu as int].current_thrd == Some(thrd_ptr),
        old_u.thrd_mp[thrd_ptr] == kernel_k_to_kernel_u(*entry).thrd_mp[thrd_ptr],
        old_u.thrd_mp[caller_ptr].owning_prc == entry.thrd_mp.spec_index(caller_ptr).view().owning_prc,
        old_u.prc_mp[entry.thrd_mp.spec_index(caller_ptr).view().owning_prc].pcid == kernel_k_to_kernel_u(*entry).prc_mp[entry.thrd_mp.spec_index(caller_ptr).view().owning_prc].pcid,
        old_u == kernel_k_to_kernel_u(*snap),
        snap.ctn_mp.dom().contains(ctn_ptr),
        !(snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u() is WriteLocked),
        ({
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(local_cpu), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, new_u, pcid, Some(ctn_ptr))
        }),
    ensures caller_process_tlb_flush_step(old_u, new_u, local_cpu),
{
    kernel_thread_projection_at(entry, thrd_ptr); kernel_process_projection_at(entry, entry.thrd_mp.spec_index(caller_ptr).view().owning_prc); kernel_container_projection_at(snap, ctn_ptr);
    reveal(caller_process_tlb_flush_step);
}

/// A step from the projection of `snap`, which no cpu write-holds the cpu set of the container `ctn_ptr` in, that takes or keeps
/// this cpu's read hold on that cpu set of the running thread that `entry` projects at `thrd_ptr`, and flushes on cpu `cpu_id` the
/// `len` pages from `start_va`, 4K or 2M apart by `stride_2m`, under the PCID `pcid` of the process of that thread's recorded caller
/// `caller_ptr`, is a per-address TLB-flush step of the caller unmap.
pub proof fn caller_process_tlb_va_flush_step_from_k(
    entry: &KernelK, snap: &KernelK, old_u: KernelU, new_u: KernelU, local_cpu: CpuId, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid: Pcid,
    start_va: VAddr, len: usize, stride_2m: bool,
)
    requires
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view_rodata().view().pcid == pcid,
        old_u.cpu_arr[local_cpu as int].current_thrd == Some(thrd_ptr),
        old_u.thrd_mp[thrd_ptr] == kernel_k_to_kernel_u(*entry).thrd_mp[thrd_ptr],
        old_u.thrd_mp[caller_ptr].owning_prc == entry.thrd_mp.spec_index(caller_ptr).view().owning_prc,
        old_u.prc_mp[entry.thrd_mp.spec_index(caller_ptr).view().owning_prc].pcid == kernel_k_to_kernel_u(*entry).prc_mp[entry.thrd_mp.spec_index(caller_ptr).view().owning_prc].pcid,
        old_u == kernel_k_to_kernel_u(*snap),
        snap.ctn_mp.dom().contains(ctn_ptr),
        !(snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u() is WriteLocked),
        ({
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(local_cpu), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            new_u == locked || ({
                &&& kernel_u_cpu_tlb_va_flushed(locked, new_u, cpu_id, pcid, start_va, len, stride_2m, ctn_ptr)
                &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..locked })
                &&& new_u.cpu_tlb == locked.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb[(cpu_id, pcid)])
            })
        }),
    ensures caller_process_tlb_va_flush_step(old_u, new_u, local_cpu, start_va, len, stride_2m),
{
    kernel_thread_projection_at(entry, thrd_ptr); kernel_process_projection_at(entry, entry.thrd_mp.spec_index(caller_ptr).view().owning_prc); kernel_container_projection_at(snap, ctn_ptr);
    reveal(caller_process_tlb_va_flush_step);
}

/// The caller write-holding its cpu and thread and holding the pagetable of the thread's present process in either mode, while
/// the range is not fully cleared and its next page has a present 4K RAM leaf, satisfies the leaf precondition and projects its K
/// anchors.
pub proof fn unmap_caller_4k_leaf_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, range: VaRange4k, unmapped: usize,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.pt_mp.dom().contains(pagetable),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_ctn == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: false }),
        unmapped < range.len,
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k().dom().contains(range.view()[unmapped as int]),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k()[range.view()[unmapped as int]].present,
        !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k()[range.view()[unmapped as int]].is_io,
    ensures
        unmap_caller_4k_leaf_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[caller_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: false }),
{
    reveal(unmap_caller_4k_leaf_step_pre);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, caller_ptr, None);
    krnl.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id()); kernel_thread_projection_at(krnl, thrd_ptr); kernel_thread_projection_at(krnl, caller_ptr);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr); kernel_process_projection_at(krnl, prc_ptr);
}

/// Clearing the next page `va` of the range under the unmap locks and advancing the progress is the leaf step on `pre`/`post`.
pub proof fn unmap_caller_4k_leaf_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, va: VAddr, range: VaRange4k, unmapped: usize, progress: Option<SyscallProgress>,
)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        pre.thrd_mp[caller_ptr].owning_prc == prc_ptr,
        pre.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: false }),
        progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped: (unmapped + 1) as usize, flushed: false }),
        range.view()[unmapped as int] == va,
        post == (KernelU {
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                pt: Some(PageTableU { mapping_4k: pre.prc_mp[prc_ptr].pt->Some_0.mapping_4k.remove(va), ..pre.prc_mp[prc_ptr].pt->Some_0 }),
                ..pre.prc_mp[prc_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: progress, ..pre.thrd_mp[thrd_ptr] }),
            ..pre
        }),
    ensures unmap_caller_4k_leaf_step(pre, post, cpu_id),
{ reveal(unmap_caller_4k_leaf_step); }

/// The caller write-holding its cpu and thread and holding the pagetable of the thread's present process in either mode after
/// clearing the whole range and before recording the flush, while the thread's container exists, satisfies the flush
/// precondition and projects its K anchors.
pub proof fn unmap_caller_4k_flush_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot,
    pcid: Pcid, range: VaRange4k,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_ctn == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
    ensures
        unmap_caller_4k_flush_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[caller_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pcid == pcid,
{
    reveal(unmap_caller_4k_flush_step_pre);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, caller_ptr, None);
    krnl.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id()); kernel_thread_projection_at(krnl, thrd_ptr); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
}

/// The start `snap` of a per-address TLB-flush step, which keeps the `entry` objects of the cpu `cpu_id`, thread, process,
/// and containers that `lctx` holds, the `entry` view of the page table it holds, and the thread's hold on that table, projects
/// the caller's thread, process, and container `ctn_ptr` as each per-address TLB-flush step of the range requires.
pub proof fn caller_process_tlb_va_flush_snapshot_pre_from_k(snap: &KernelK, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
    ctn_ptr: RwLockContainerPtr)
    requires
        lctx.cpu_id() == cpu_id, snap.inv(),
        entry.inv(),
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.dom().contains(caller_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(caller_ptr)),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        lctx.pagetable_lock_map().dom().contains(pagetable),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().pt_ptr == pagetable,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().zombie,
        !(entry.cpu_op.view().view()[cpu_id as int] is User),
        held_threads_unchanged(entry.thrd_mp, snap.thrd_mp, lctx),
        held_processes_unchanged(entry.prc_mp, snap.prc_mp, lctx),
        held_containers_unchanged(entry.ctn_mp, snap.ctn_mp, lctx),
        snap.ctn_mp.dom().contains(ctn_ptr),
        snap.cpu_arr.spec_index(cpu_id).view().locking_thread() == entry.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        snap.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        snap.cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int],
        entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> snap.cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id],
        snap.cpu_fp.view().view().spec_index(cpu_id as int) == entry.cpu_fp.view().view().spec_index(cpu_id as int),
        snap.pt_mp.dom().contains(pagetable),
        snap.pt_mp.spec_index(pagetable).view() == entry.pt_mp.spec_index(pagetable).view(),
        snap.pt_mp.spec_index(pagetable).locked_by_thread(lctx.thread_id()),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*snap);
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& u.thrd_mp.dom().contains(caller_ptr)
            &&& u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].lock_state == entry_u.prc_mp[prc_ptr].lock_state
            &&& u.prc_mp[prc_ptr].pt is Some
            &&& !(u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& u.ctn_mp.dom().contains(ctn_ptr)
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& u.kernel_l4_end == entry_u.kernel_l4_end
        }),
{
    hide(typed_lock_maps_aligned);
    let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
    cpu_array_wf_at(entry.cpu_arr, entry.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(entry.thrd_mp, entry.cpu_arr, cpu_id); thread_cpu_wf_thread_at(entry.thrd_mp, entry.cpu_arr, thrd_ptr);
    cpu_array_wf_at(snap.cpu_arr, snap.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(snap.thrd_mp, snap.cpu_arr, cpu_id);
    process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, caller_ptr); process_thread_wf_thread_at(snap.prc_mp, snap.thrd_mp, caller_ptr);
    process_pagetable_wf_process_at(entry.prc_mp, entry.pt_mp, prc_ptr); process_pagetable_wf_process_at(snap.prc_mp, snap.pt_mp, prc_ptr);
    write_held_context_implies_projected_context_write_locked(entry, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(entry, lctx, cpu_id, prc_ptr, caller_ptr, None);
    kernel_cpu_projection_at(snap, cpu_id); kernel_cpu_projection_at(entry, cpu_id);
    kernel_thread_projection_at(snap, thrd_ptr); kernel_thread_projection_at(snap, caller_ptr); kernel_thread_projection_at(entry, thrd_ptr); kernel_thread_projection_at(entry, caller_ptr);
    cpu_trap_frame_wf_at(entry.cpu_trap_frame.view().view(), entry.cpu_arr, cpu_id);
    kernel_process_projection_at(snap, prc_ptr); kernel_process_projection_at(entry, prc_ptr);
    container_thread_wf_thread_at(entry.ctn_mp, entry.thrd_mp, thrd_ptr); kernel_container_projection_at(snap, ctn_ptr); kernel_container_projection_at(entry, ctn_ptr);
    kernel_l4_end_projection_at(snap, pagetable); kernel_l4_end_projection_at(entry, pagetable);
    kernel_pagetable_mappings_projection_at(snap, prc_ptr);
}

/// The per-address TLB-flush steps `steps[start + k]` started at `snaps[k]`, each keeping what
/// `caller_process_tlb_va_flush_snapshot_pre_from_k` asks of `entry` and `lctx`, project the caller's thread, process, and container
/// `ctn_ptr` as each per-address TLB-flush step of the range requires, for the first `count` of them.
pub proof fn caller_process_tlb_va_flush_steps_from_k(steps: Seq<KernelStep>, start: int, snaps: Seq<KernelK>, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, ctn_ptr: RwLockContainerPtr, start_va: VAddr, len: usize, stride_2m: bool, count: int)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start,
        0 <= count <= snaps.len(),
        start + snaps.len() <= steps.len(),
        entry.inv(),
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.dom().contains(caller_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(caller_ptr)),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        lctx.pagetable_lock_map().dom().contains(pagetable),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().pt_ptr == pagetable,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().zombie,
        !(entry.cpu_op.view().view()[cpu_id as int] is User),
        forall|k: int| #![trigger snaps[k]] 0 <= k < snaps.len() ==> {
            &&& steps[start + k].old_u == kernel_k_to_kernel_u(snaps[k])
            &&& caller_process_tlb_va_flush_step(steps[start + k].old_u, steps[start + k].new_u, cpu_id, start_va, len, stride_2m)
            &&& snaps[k].inv()
            &&& held_threads_unchanged(entry.thrd_mp, snaps[k].thrd_mp, lctx)
            &&& held_processes_unchanged(entry.prc_mp, snaps[k].prc_mp, lctx)
            &&& held_containers_unchanged(entry.ctn_mp, snaps[k].ctn_mp, lctx)
            &&& snaps[k].ctn_mp.dom().contains(ctn_ptr)
            &&& snaps[k].cpu_arr.spec_index(cpu_id).view().locking_thread() == entry.cpu_arr.spec_index(cpu_id).view().locking_thread()
            &&& snaps[k].cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr)
            &&& snaps[k].cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int]
            &&& entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> snaps[k].cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id]
            &&& snaps.spec_index(k).cpu_fp.view().view().spec_index(cpu_id as int) == entry.cpu_fp.view().view().spec_index(cpu_id as int)
            &&& snaps[k].pt_mp.dom().contains(pagetable)
            &&& snaps[k].pt_mp.spec_index(pagetable).view() == entry.pt_mp.spec_index(pagetable).view()
            &&& snaps[k].pt_mp.spec_index(pagetable).locked_by_thread(lctx.thread_id())
        },
    ensures
        forall|j: int| #![trigger steps[j]] start <= j < start + count ==> {
            let old_u = steps[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
            &&& caller_process_tlb_va_flush_step(old_u, steps[j].new_u, cpu_id, start_va, len, stride_2m)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> old_u.prc_mp[prc_ptr].lock_state == entry_u.prc_mp[prc_ptr].lock_state
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> old_u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& old_u.kernel_l4_end == entry_u.kernel_l4_end
        },
    decreases count,
{
    if count > 0 {
        caller_process_tlb_va_flush_steps_from_k(steps, start, snaps, entry, lctx, cpu_id, thrd_ptr, caller_ptr, pagetable, ctn_ptr, start_va, len, stride_2m, count - 1);
        caller_process_tlb_va_flush_snapshot_pre_from_k(&snaps[count - 1], entry, lctx, cpu_id, thrd_ptr, caller_ptr, pagetable, ctn_ptr);
    }
}

/// The start `snap` of a TLB-flush step, which keeps the `entry` objects of the cpu `cpu_id`, thread, process, and containers
/// that `lctx` holds, the `entry` higher half of the page table it holds up to the table stale-CPU record (and, while
/// write-held, its lock owner, mappings, window locks, and PCI mapping counts), the thread's hold on that table, and no write
/// hold on the cpu set of container `ctn_ptr`, projects the caller's thread, process, and container as each TLB-flush step of
/// the range requires.
pub proof fn caller_process_tlb_flush_snapshot_pre_from_k(snap: &KernelK, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
    ctn_ptr: RwLockContainerPtr)
    requires
        lctx.cpu_id() == cpu_id, snap.inv(),
        entry.inv(),
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.dom().contains(caller_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(caller_ptr)),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        lctx.pagetable_lock_map().dom().contains(pagetable),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().pt_ptr == pagetable,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().zombie,
        !(entry.cpu_op.view().view()[cpu_id as int] is User),
        held_threads_unchanged(entry.thrd_mp, snap.thrd_mp, lctx),
        held_processes_unchanged(entry.prc_mp, snap.prc_mp, lctx),
        held_containers_unchanged(entry.ctn_mp, snap.ctn_mp, lctx),
        snap.ctn_mp.dom().contains(ctn_ptr),
        snap.cpu_arr.spec_index(cpu_id).view().locking_thread() == entry.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        snap.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        snap.cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int],
        entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> snap.cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id],
        snap.cpu_fp.view().view().spec_index(cpu_id as int) == entry.cpu_fp.view().view().spec_index(cpu_id as int),
        snap.pt_mp.dom().contains(pagetable),
        snap.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: snap.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry.pt_mp.spec_index(pagetable).view().higher }),
        snap.pt_mp.spec_index(pagetable).locked_by_thread(lctx.thread_id()),
        !(snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u() is WriteLocked),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> {
            &&& snap.pt_mp.spec_index(pagetable).locking_thread() == entry.pt_mp.spec_index(pagetable).locking_thread()
            &&& whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_4k()
            &&& whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_2m()
            &&& whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_1g()
            &&& whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).lower.pt_window_locks
            &&& snap.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == entry.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
        },
    ensures
        ({
            let u = kernel_k_to_kernel_u(*snap);
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
            &&& u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& u.thrd_mp.dom().contains(caller_ptr)
            &&& u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& u.prc_mp.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].lock_state == entry_u.prc_mp[prc_ptr].lock_state
            &&& u.prc_mp[prc_ptr].pt is Some
            &&& !(u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].pt == entry_u.prc_mp[prc_ptr].pt
            &&& u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> u.prc_mp[prc_ptr].depth == entry_u.prc_mp[prc_ptr].depth
            &&& u.ctn_mp.dom().contains(ctn_ptr)
            &&& !(u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& u.kernel_l4_end == entry_u.kernel_l4_end
        }),
{
    let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
    cpu_array_wf_at(entry.cpu_arr, entry.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(entry.thrd_mp, entry.cpu_arr, cpu_id); thread_cpu_wf_thread_at(entry.thrd_mp, entry.cpu_arr, thrd_ptr);
    cpu_array_wf_at(snap.cpu_arr, snap.dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(snap.thrd_mp, snap.cpu_arr, cpu_id);
    process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, caller_ptr); process_thread_wf_thread_at(snap.prc_mp, snap.thrd_mp, caller_ptr);
    process_pagetable_wf_process_at(entry.prc_mp, entry.pt_mp, prc_ptr); process_pagetable_wf_process_at(snap.prc_mp, snap.pt_mp, prc_ptr);
    write_held_context_implies_projected_context_write_locked(entry, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(entry, lctx, cpu_id, prc_ptr, caller_ptr, None);
    kernel_cpu_projection_at(snap, cpu_id); kernel_cpu_projection_at(entry, cpu_id);
    kernel_thread_projection_at(snap, thrd_ptr); kernel_thread_projection_at(snap, caller_ptr); kernel_thread_projection_at(entry, thrd_ptr); kernel_thread_projection_at(entry, caller_ptr);
    cpu_trap_frame_wf_at(entry.cpu_trap_frame.view().view(), entry.cpu_arr, cpu_id);
    kernel_process_projection_at(snap, prc_ptr); kernel_process_projection_at(entry, prc_ptr);
    container_thread_wf_thread_at(entry.ctn_mp, entry.thrd_mp, thrd_ptr); kernel_container_projection_at(snap, ctn_ptr); kernel_container_projection_at(entry, ctn_ptr);
    kernel_l4_end_projection_at(snap, pagetable); kernel_l4_end_projection_at(entry, pagetable);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        entry.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(snap, prc_ptr);
}

/// The TLB-flush steps `steps[start + k]` started at `snaps[k]`, each keeping what `caller_process_tlb_flush_snapshot_pre_from_k`
/// asks of `entry` and `lctx`, take or keep this cpu's read hold on the cpu set of container `ctn_ptr`, clear at most the TLB
/// of `pcid`, and project the caller's thread, process, and container as each TLB-flush step of the range requires, for the
/// first `count` of them.
pub proof fn caller_process_tlb_flush_steps_from_k(steps: Seq<KernelStep>, start: int, snaps: Seq<KernelK>, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, ctn_ptr: RwLockContainerPtr, pcid: Pcid, count: int)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start,
        0 <= count <= snaps.len(),
        start + snaps.len() <= steps.len(),
        entry.inv(),
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.dom().contains(caller_ptr),
        !thread_is_dangling(entry.thrd_mp.spec_index(caller_ptr)),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        lctx.pagetable_lock_map().dom().contains(pagetable),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view_rodata().view().pcid == pcid,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_prc).view().zombie,
        !(entry.cpu_op.view().view()[cpu_id as int] is User),
        forall|k: int| #![trigger snaps[k]] 0 <= k < snaps.len() ==> {
            &&& steps[start + k].old_u == kernel_k_to_kernel_u(snaps[k])
            &&& caller_process_tlb_flush_step(steps[start + k].old_u, steps[start + k].new_u, cpu_id)
            &&& snaps[k].inv()
            &&& held_threads_unchanged(entry.thrd_mp, snaps[k].thrd_mp, lctx)
            &&& held_processes_unchanged(entry.prc_mp, snaps[k].prc_mp, lctx)
            &&& held_containers_unchanged(entry.ctn_mp, snaps[k].ctn_mp, lctx)
            &&& snaps[k].ctn_mp.dom().contains(ctn_ptr)
            &&& snaps[k].cpu_arr.spec_index(cpu_id).view().locking_thread() == entry.cpu_arr.spec_index(cpu_id).view().locking_thread()
            &&& snaps[k].cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr)
            &&& snaps[k].cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int]
            &&& entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> snaps[k].cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id]
            &&& snaps.spec_index(k).cpu_fp.view().view().spec_index(cpu_id as int) == entry.cpu_fp.view().view().spec_index(cpu_id as int)
            &&& snaps[k].pt_mp.dom().contains(pagetable)
            &&& snaps[k].pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: snaps[k].pt_mp.spec_index(pagetable).view().higher.table_stale_cpus,
                ..entry.pt_mp.spec_index(pagetable).view().higher })
            &&& snaps[k].pt_mp.spec_index(pagetable).locked_by_thread(lctx.thread_id())
            &&& !(snaps[k].cpu_set_mp.spec_index(snaps[k].ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u() is WriteLocked)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> {
                &&& snaps[k].pt_mp.spec_index(pagetable).locking_thread() == entry.pt_mp.spec_index(pagetable).locking_thread()
                &&& whole_pagetable(snaps[k].pt_mp, snaps[k].pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_4k()
                &&& whole_pagetable(snaps[k].pt_mp, snaps[k].pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_2m()
                &&& whole_pagetable(snaps[k].pt_mp, snaps[k].pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_1g()
                &&& whole_pagetable(snaps[k].pt_mp, snaps[k].pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).lower.pt_window_locks
                &&& snaps[k].pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == entry.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
            }
        },
    ensures
        forall|j: int| #![trigger steps[j]] start <= j < start + count ==> {
            let old_u = steps[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_prc;
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            &&& steps[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, steps[j].new_u, pcid, Some(ctn_ptr))
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> old_u.prc_mp[prc_ptr].lock_state == entry_u.prc_mp[prc_ptr].lock_state
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> old_u.prc_mp[prc_ptr].pt == entry_u.prc_mp[prc_ptr].pt
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> old_u.prc_mp[prc_ptr].depth == entry_u.prc_mp[prc_ptr].depth
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
            &&& !(old_u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> old_u.ctn_mp[ctn_ptr].lock_state is WriteLocked
            &&& old_u.kernel_l4_end == entry_u.kernel_l4_end
        },
    decreases count,
{
    if count > 0 {
        caller_process_tlb_flush_steps_from_k(steps, start, snaps, entry, lctx, cpu_id, thrd_ptr, caller_ptr, pagetable, ctn_ptr, pcid, count - 1);
        caller_process_tlb_flush_snapshot_pre_from_k(&snaps[count - 1], entry, lctx, cpu_id, thrd_ptr, caller_ptr, pagetable, ctn_ptr);
        kernel_thread_projection_at(entry, thrd_ptr); kernel_thread_projection_at(entry, caller_ptr); kernel_process_projection_at(entry, entry.thrd_mp.spec_index(caller_ptr).view().owning_prc);
        reveal(caller_process_tlb_flush_step);
    }
}

/// Recording the flush in the progress and releasing this cpu's read hold on the cpu set of the thread's container is the
/// record flush step on `pre`/`post`.
pub proof fn unmap_caller_4k_record_flush_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, range: VaRange4k, unmapped: usize, progress: Option<SyscallProgress>,
    cpu_set_lock: LockStateU,
)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: false }),
        pre.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: true }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.ctn_mp[ctn_ptr].cpu_set_lock.read_held_by(cpu_id),
        cpu_set_lock == pre.ctn_mp[ctn_ptr].cpu_set_lock.without_reader(cpu_id),
        post == (KernelU {
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: progress, ..pre.thrd_mp[thrd_ptr] }),
            ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock, ..pre.ctn_mp[ctn_ptr] }),
            ..pre
        }),
    ensures
        unmap_caller_4k_record_flush_step(pre, post, cpu_id),
{ reveal(unmap_caller_4k_record_flush_step); }

/// A leaf step pushed after middle steps that start at `start` is a middle step.
pub proof fn unmap_caller_4k_middle_steps_from_leaf(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_caller_4k_leaf_step_pre(pre, cpu_id),
        unmap_caller_4k_leaf_step(pre, post, cpu_id),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(unmap_caller_4k_middle_step); }

/// TLB flushes of the caller's PCID, recorded after middle steps that start at `start` while the caller's held
/// objects keep their projection at `entry`, leave only middle steps.
pub proof fn unmap_caller_4k_middle_steps_from_tlb_flush(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    ctn_ptr: RwLockContainerPtr, pcid: Pcid,
)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        unmap_caller_4k_flush_step_pre(entry, cpu_id),
        entry.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        entry.thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        entry.thrd_mp[caller_ptr].owning_prc == prc_ptr,
        entry.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        entry.prc_mp[prc_ptr].pcid == pcid,
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < entry.thrd_mp[thrd_ptr].syscall_progress->Some_0->UnmapCaller4k_range.len,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            &&& steps.view()[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, steps.view()[j].new_u, pcid, Some(ctn_ptr))
            &&& !(old_u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(unmap_caller_4k_middle_step); reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); }

/// The record flush step pushed after middle steps that start at `start` is a middle step.
pub proof fn unmap_caller_4k_middle_steps_from_flushed(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_caller_4k_flush_step_pre(pre, cpu_id),
        unmap_caller_4k_record_flush_step(pre, post, cpu_id),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(unmap_caller_4k_middle_step); }

/// Quota refunds to the caller's container chain, which credit the thread's container `ctn_ptr` only with the thread's direct pending
/// amount `direct` and only when it would take the thread's quota `quota` past the cap, after middle steps that start at `start`
/// leave only middle steps.
pub proof fn unmap_caller_4k_middle_steps_from_refund(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, progress: Option<SyscallProgress>, quota: usize, direct: usize)
    requires
        index_valid(NUM_CPUS, cpu_id),
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        progress is Some,
        progress->Some_0 is UnmapCaller4k,
        progress->Some_0->UnmapCaller4k_unmapped == progress->Some_0->UnmapCaller4k_range.len,
        progress->Some_0->UnmapCaller4k_flushed,
        direct == 0 || quota + direct > THREAD_QUOTA_4K_REFUND_CAP,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            &&& kernel_u_container_quota_4k_increased(old_u, steps.view()[j].new_u, ctn_ptr)
            &&& caller_process_pagetable_op_in_progress(old_u, cpu_id)
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr
            &&& old_u.thrd_mp[thrd_ptr].quota_4k == quota
            &&& steps.view()[j].new_u.ctn_mp[ctn_ptr] != old_u.ctn_mp[ctn_ptr] ==> 0 < direct && steps.view()[j].new_u.ctn_mp[ctn_ptr].quota_4k == old_u.ctn_mp[ctn_ptr].quota_4k + direct
            &&& old_u.thrd_mp[thrd_ptr].syscall_progress == progress
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(unmap_caller_4k_middle_step); reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); }

/// Moving the direct pending 4K quota of the running thread `thrd_ptr` into its 4K quota, which stays at most
/// `THREAD_QUOTA_4K_REFUND_CAP`, from `pre` to `post` after the flush is recorded and under the unmap locks, and recording it after
/// middle steps that start at `start` leaves only middle steps.
pub proof fn unmap_caller_4k_thread_refund_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, range: VaRange4k,
)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.pt_mp.dom().contains(pagetable),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: true }),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            direct_free_quota_pending_4k: post.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k < post.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= THREAD_QUOTA_4K_REFUND_CAP,
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{
    reveal(unmap_caller_4k_middle_step); reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step);
    write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, thrd_ptr, None); write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, caller_ptr, None);
    if !typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_process_projection_at(pre, prc_ptr); kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(pre, caller_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, ..pre_u.thrd_mp[thrd_ptr] }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Clearing `va`, the `unmapped`-th page of the range, from `pre` to `post` under the unmap locks and recording it after
/// middle steps that start at `start` leaves only middle steps.
pub proof fn unmap_caller_4k_leaf_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, range: VaRange4k, unmapped: usize, va: VAddr,
)
    requires
        lctx.cpu_id() == cpu_id, process_objects_wf(post.prc_mp),
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped, flushed: false }),
        unmapped < range.len,
        range.view()[unmapped as int] == va,
        pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        pre.pt_mp.dom().contains(pagetable),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable)),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher.prc_ptr == pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va].present,
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va].is_io,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k()
            == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().insert(va, MapEntry { present: false, ..whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va] }),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks,
        post.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: (unmapped + 1) as usize, flushed: false }),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{
    kernel_pagetable_4k_present_cleared_and_progress_changed_implies_u_step(pre, post, pagetable, va, thrd_ptr);
    unmap_caller_4k_leaf_step_pre_from_k(pre, lctx, cpu_id, prc_ptr, thrd_ptr, caller_ptr, pagetable, range, unmapped);
    unmap_caller_4k_leaf_step_from_u(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, prc_ptr, thrd_ptr, caller_ptr, va, range, unmapped, post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view());
    unmap_caller_4k_middle_steps_from_leaf(steps, before, start, kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id);
}

/// TLB flushes of the caller's PCID recorded from `entry` after middle steps that start at `start`, while the caller
/// write-holds its cpu and thread and holds the pagetable of the thread's present process with the whole range cleared and
/// the thread's container exists, leave only middle steps.
pub proof fn unmap_caller_4k_tlb_flush_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange4k,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        entry.prc_mp.dom().contains(prc_ptr),
        entry.ctn_mp.dom().contains(ctn_ptr),
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < range.len,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            &&& steps.view()[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, steps.view()[j].new_u, pcid, Some(ctn_ptr))
            &&& !(old_u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{
    unmap_caller_4k_flush_step_pre_from_k(entry, lctx, cpu_id, prc_ptr, thrd_ptr, caller_ptr, ctn_ptr, pagetable, pcid, range);
    unmap_caller_4k_middle_steps_from_tlb_flush(steps, before, start, kernel_k_to_kernel_u(*entry), cpu_id, thrd_ptr, caller_ptr, prc_ptr, ctn_ptr, pcid);
}

/// Per-address TLB flushes of the range's addresses under the caller's PCID, recorded after middle steps that start at
/// `start` while the caller's held objects keep their projection at `entry` and the range has at most
/// `TLB_FLUSH_VA_RANGE_MAX_PAGES_4K` pages, leave only middle steps.
pub proof fn unmap_caller_4k_middle_steps_from_tlb_va_flush(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    range: VaRange4k,
)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        unmap_caller_4k_flush_step_pre(entry, cpu_id),
        entry.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        entry.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
        range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            &&& caller_process_tlb_va_flush_step(old_u, steps.view()[j].new_u, cpu_id, range.start, range.len, false)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
        entry.thrd_mp[thrd_ptr].caller == Some(caller_ptr),
        entry.thrd_mp[caller_ptr].owning_prc == prc_ptr,
        entry.thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(unmap_caller_4k_middle_step); reveal(unmap_caller_4k_flush_step_pre); }

/// Per-address TLB flushes of the range's addresses under the caller's PCID recorded from `entry` after middle steps that
/// start at `start`, while the caller write-holds its cpu and thread and holds the pagetable of the thread's present process
/// with the whole range of at most `TLB_FLUSH_VA_RANGE_MAX_PAGES_4K` pages cleared and the thread's container exists, leave
/// only middle steps.
pub proof fn unmap_caller_4k_tlb_va_flush_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange4k,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        entry.prc_mp.dom().contains(prc_ptr),
        entry.ctn_mp.dom().contains(ctn_ptr),
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
        range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            &&& caller_process_tlb_va_flush_step(old_u, steps.view()[j].new_u, cpu_id, range.start, range.len, false)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.thrd_mp.dom().contains(caller_ptr)
            &&& old_u.thrd_mp[caller_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[caller_ptr].state == entry_u.thrd_mp[caller_ptr].state
            &&& old_u.thrd_mp[caller_ptr].owning_prc == prc_ptr
            &&& old_u.thrd_mp[caller_ptr].owning_ctn == ctn_ptr
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{
    unmap_caller_4k_flush_step_pre_from_k(entry, lctx, cpu_id, prc_ptr, thrd_ptr, caller_ptr, ctn_ptr, pagetable, pcid, range);
    unmap_caller_4k_middle_steps_from_tlb_va_flush(steps, before, start, kernel_k_to_kernel_u(*entry), cpu_id, thrd_ptr, caller_ptr, prc_ptr, ctn_ptr, range);
}

/// Recording the flush in the progress from `pre` to `post` after middle steps that start at `start`, where `pre` extends
/// the step's start `snap` by page-table ghost state and by this thread's released read hold on the cpu set of its
/// container, while the caller write-holds its cpu and thread and holds the pagetable of the thread's present process with
/// the whole range cleared, leaves only middle steps.
pub proof fn unmap_caller_4k_flushed_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, snap: &KernelK, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange4k,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_caller_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*snap), new_u: kernel_k_to_kernel_u(*post) }),
        pre.inv(),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: false }),
        *pre == (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, cpu_set_mp: pre.cpu_set_mp, ..*snap }),
        pre.pt_mp.dom() == snap.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(pt)] snap.pt_mp.dom().contains(pt) ==> {
            &&& pre.pt_mp.spec_index(pt).locking_thread() == snap.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_1g()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).lower.pt_window_locks
            &&& pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == snap.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
        },
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.cpu_set_mp.unchanged_except(&snap.cpu_set_mp, pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed()
            == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
        snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().read_held_by(cpu_id),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u() == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().without_reader(cpu_id),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: true }),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
{
    let cpu_set_lock = kernel_k_to_kernel_u(*snap).ctn_mp[ctn_ptr].cpu_set_lock.without_reader(cpu_id);
    kernel_cpu_tlb_flushed_cpu_set_runlocked_and_progress_changed_implies_u_step(snap, pre, post, cpu_id, ctn_ptr, thrd_ptr);
    unmap_caller_4k_flush_step_pre_from_k(pre, lctx, cpu_id, prc_ptr, thrd_ptr, caller_ptr, ctn_ptr, pagetable, pcid, range);
    assert(unmap_caller_4k_flush_step_pre(kernel_k_to_kernel_u(*snap), cpu_id)) by { reveal(unmap_caller_4k_flush_step_pre); };
    unmap_caller_4k_record_flush_step_from_u(kernel_k_to_kernel_u(*snap), kernel_k_to_kernel_u(*post), cpu_id, thrd_ptr, caller_ptr, ctn_ptr, range, range.len, post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), cpu_set_lock);
    unmap_caller_4k_middle_steps_from_flushed(steps, before, start, kernel_k_to_kernel_u(*snap), kernel_k_to_kernel_u(*post), cpu_id);
}

/// The refund steps `steps[start + k]` started at `refunds[k]`, each keeping the `entry` objects of the held cpus and of the held
/// threads other than the refunding running thread `thrd_ptr` under the typed lock maps of `held`, start a caller page-table operation
/// of the running thread of `held`'s cpu, whose write-held recorded caller `caller_ptr` of the thread's container `ctn_ptr`, blocked
/// by the page-fault entry, has the process `prc_ptr`, whose page table `held` holds, as each refund step of the caller unmap requires,
/// for the first `count` of them.
pub proof fn unmap_caller_4k_refund_steps_from_k(steps: Seq<KernelStep>, start: int, refunds: Seq<KernelK>, entry: &KernelK, held: &LocalContext, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, count: int)
    requires
        0 <= start,
        0 <= count <= refunds.len(),
        start + refunds.len() <= steps.len(),
        index_valid(NUM_CPUS, held.cpu_id()),
        typed_lock_map_contains_mode(held.cpu_lock_map(), held.cpu_id(), TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        held.pagetable_lock_map().dom().contains(pagetable),
        caller_ptr != thrd_ptr,
        entry.cpu_arr.spec_index(held.cpu_id()).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        entry.thrd_mp.dom().contains(caller_ptr),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        entry.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(caller_ptr).view().prc_pt_ptr == pagetable,
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        forall|k: int| #![trigger refunds[k]] 0 <= k < refunds.len() ==> {
            &&& steps[start + k].old_u == kernel_k_to_kernel_u(refunds[k])
            &&& refunds[k].thrd_mp.dom().contains(thrd_ptr)
            &&& refunds[k].thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..entry.thrd_mp.spec_index(thrd_ptr).view() })
            &&& refunds[k].inv()
            &&& typed_lock_maps_aligned(&refunds[k], held)
            &&& held_threads_unchanged_except(entry.thrd_mp, refunds[k].thrd_mp, held, set![thrd_ptr])
            &&& held_cpus_unchanged(entry.cpu_arr, refunds[k].cpu_arr, held)
        },
    ensures
        forall|j: int| #![trigger steps[j]] start <= j < start + count ==> caller_process_pagetable_op_in_progress(steps[j].old_u, held.cpu_id()),
    decreases count,
{
    if count > 0 {
        unmap_caller_4k_refund_steps_from_k(steps, start, refunds, entry, held, thrd_ptr, caller_ptr, prc_ptr, ctn_ptr, pagetable, count - 1);
        let s = refunds[count - 1];
        process_thread_wf_thread_at(s.prc_mp, s.thrd_mp, caller_ptr); process_pagetable_wf_process_at(s.prc_mp, s.pt_mp, prc_ptr);
        write_held_context_implies_projected_context_write_locked(&s, held, held.cpu_id(), prc_ptr, caller_ptr, None);
        write_held_context_implies_projected_context_write_locked(&s, held, held.cpu_id(), prc_ptr, thrd_ptr, None);
        if typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
            s.pt_mp.typed_lock_map_aligned_write_at(held.pagetable_lock_map(), held.thread_id(), pagetable);
        } else {
            s.pt_mp.typed_lock_map_aligned_read_at(held.pagetable_lock_map(), held.thread_id(), pagetable);
        }
        kernel_process_projection_at(&s, prc_ptr); kernel_thread_projection_at(&s, thrd_ptr); kernel_thread_projection_at(&s, caller_ptr);
    }
}
} // verus!
