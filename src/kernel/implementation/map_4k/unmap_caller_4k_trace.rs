use vstd::prelude::*;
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
pub proof fn unmap_caller_4k_tlb_flush_step_pre_from_k(
    krnl: &KernelK, entry: &KernelK, lctx: &LocalContext, held: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
    snap_u: KernelU, ctn_ptr: RwLockContainerPtr,
)
    requires
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        snap_u.container_map.dom().contains(ctn_ptr),
        kernel_k_to_kernel_u(*krnl) == (KernelU {
            cpu_tlb: krnl.cpu_tlb.view(),
            container_map: snap_u.container_map.insert(ctn_ptr, ContainerU { cpu_set_lock: snap_u.container_map[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..snap_u.container_map[ctn_ptr] }),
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
        entry.thrd_mp.spec_index(caller_ptr).view().owning_container == ctn_ptr,
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc).view().pagetable == pagetable,
        entry.pt_mp.dom().contains(pagetable),
        !entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc).view().zombie,
        held.pagetable_lock_map().dom().contains(pagetable),
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        krnl.cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int],
        !(krnl.cpu_op.view().view()[cpu_id as int] is User),
        entry.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> krnl.cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id],
        held_threads_unchanged(entry.thrd_mp, krnl.thrd_mp, held),
        held_processes_unchanged(entry.prc_mp, krnl.prc_mp, held),
        krnl.pt_mp.dom().contains(pagetable),
        krnl.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: krnl.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry.pt_mp.spec_index(pagetable).view().higher }),
        typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> {
            &&& krnl.pt_mp.spec_index(pagetable).locking_thread() == entry.pt_mp.spec_index(pagetable).locking_thread()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_4k()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_2m()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).mapping_1g()
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pagetable_window_locks == whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable).lower.pagetable_window_locks
            &&& krnl.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == entry.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
        },
    ensures
        ({
            let u = snap_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_proc;
            &&& u.cpu_array[cpu_id as int].lock_state is WriteLocked
            &&& u.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& u.thread_map.dom().contains(thrd_ptr)
            &&& u.thread_map[thrd_ptr] == entry_u.thread_map[thrd_ptr]
            &&& u.thread_map.dom().contains(caller_ptr)
            &&& u.thread_map[caller_ptr].lock_state is WriteLocked
            &&& u.thread_map[caller_ptr].owning_proc == prc_ptr
            &&& u.thread_map[caller_ptr].owning_container == ctn_ptr
            &&& u.process_map.dom().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(held.process_lock_map(), prc_ptr, TypedLockMode::Write) ==> u.process_map[prc_ptr].lock_state == entry_u.process_map[prc_ptr].lock_state
            &&& u.process_map[prc_ptr].pagetable is Some
            &&& !(u.process_map[prc_ptr].pagetable->Some_0.lock_state is Unlocked)
            &&& typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Write) ==> u.process_map[prc_ptr].pagetable == entry_u.process_map[prc_ptr].pagetable
            &&& u.process_map[prc_ptr].pcid == entry_u.process_map[prc_ptr].pcid
            &&& u.container_map.dom().contains(ctn_ptr)
            &&& typed_lock_map_contains_mode(held.container_lock_map(), ctn_ptr, TypedLockMode::Write) ==> u.container_map[ctn_ptr].lock_state is WriteLocked
            &&& u.kernel_l4_end == entry_u.kernel_l4_end
        }),
{
    let prc_ptr = entry.thrd_mp.spec_index(caller_ptr).view().owning_proc;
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
        assert(pagetable_map_user_view(krnl.pt_mp, krnl.pt_lower.view()).spec_index(pagetable) =~~= pagetable_map_user_view(entry.pt_mp, entry.pt_lower.view()).spec_index(pagetable));
    } else {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
}

/// A step that takes or keeps this cpu's read hold on the cpu set of the container `ctn_ptr` of the running thread that `entry`
/// projects at `thrd_ptr`, and clears at most the TLB of `pcid`, the PCID of the process of that thread's recorded caller
/// `caller_ptr`, is a TLB-flush step of the caller unmap.
pub proof fn unmap_caller_4k_tlb_flush_step_from_k(entry: &KernelK, old_u: KernelU, new_u: KernelU, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid: Pcid)
    requires
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid == pcid,
        old_u.cpu_array[local_cpu as int].current_thread == Some(thrd_ptr),
        old_u.thread_map[thrd_ptr] == kernel_k_to_kernel_u(*entry).thread_map[thrd_ptr],
        old_u.thread_map[caller_ptr].owning_proc == entry.thrd_mp.spec_index(caller_ptr).view().owning_proc,
        old_u.process_map[entry.thrd_mp.spec_index(caller_ptr).view().owning_proc].pcid == kernel_k_to_kernel_u(*entry).process_map[entry.thrd_mp.spec_index(caller_ptr).view().owning_proc].pcid,
        ({
            let locked = KernelU { container_map: old_u.container_map.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.container_map[ctn_ptr].cpu_set_lock.with_reader(local_cpu), ..old_u.container_map[ctn_ptr] }), ..old_u };
            new_u == locked || kernel_u_cpu_tlb_cleared(locked, new_u, pcid, Some(ctn_ptr))
        }),
    ensures unmap_caller_4k_tlb_flush_step(old_u, new_u, local_cpu),
{
    kernel_thread_projection_at(entry, thrd_ptr); kernel_process_projection_at(entry, entry.thrd_mp.spec_index(caller_ptr).view().owning_proc);
    reveal(unmap_caller_4k_tlb_flush_step);
}

/// A step that takes or keeps this cpu's read hold on the cpu set of the container `ctn_ptr` of the running thread that `entry`
/// projects at `thrd_ptr`, and flushes on cpu `cpu_id` the `count` pages from `va`, 4K or 2M apart by `stride_2m`, under the PCID
/// `pcid` of the process of that thread's recorded caller `caller_ptr`, is a per-address TLB-flush step of the caller unmap.
pub proof fn unmap_caller_4k_tlb_va_flush_step_from_k(
    entry: &KernelK, old_u: KernelU, new_u: KernelU, local_cpu: CpuId, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid: Pcid,
    va: VAddr, count: usize, stride_2m: bool,
)
    requires
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        entry.prc_mp.dom().contains(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc),
        ctn_ptr == entry.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        entry.prc_mp.spec_index(entry.thrd_mp.spec_index(caller_ptr).view().owning_proc).view_rodata().view().pcid == pcid,
        old_u.cpu_array[local_cpu as int].current_thread == Some(thrd_ptr),
        old_u.thread_map[thrd_ptr] == kernel_k_to_kernel_u(*entry).thread_map[thrd_ptr],
        old_u.thread_map[caller_ptr].owning_proc == entry.thrd_mp.spec_index(caller_ptr).view().owning_proc,
        old_u.process_map[entry.thrd_mp.spec_index(caller_ptr).view().owning_proc].pcid == kernel_k_to_kernel_u(*entry).process_map[entry.thrd_mp.spec_index(caller_ptr).view().owning_proc].pcid,
        ({
            let locked = KernelU { container_map: old_u.container_map.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.container_map[ctn_ptr].cpu_set_lock.with_reader(local_cpu), ..old_u.container_map[ctn_ptr] }), ..old_u };
            new_u == locked || kernel_u_cpu_tlb_va_flushed(locked, new_u, cpu_id, pcid, va, count, stride_2m, ctn_ptr)
        }),
    ensures unmap_caller_4k_tlb_va_flush_step(old_u, new_u, local_cpu, va, count, stride_2m),
{
    kernel_thread_projection_at(entry, thrd_ptr); kernel_process_projection_at(entry, entry.thrd_mp.spec_index(caller_ptr).view().owning_proc);
    reveal(unmap_caller_4k_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed);
}
} // verus!
