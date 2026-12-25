use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
use super::syscall_iommu_unmap_4k_spec::*;

verus! {
/// The K facts on the running thread's cpu and container at entry `pre` and on its container, process, thread, and IOMMU table
/// in `mid`, the state the second section starts from (`pre` itself for a rejection at the container lock), decide the result
/// `ret`.
pub(super) proof fn iommu_unmap_4k_result_from_k(pre: &KernelK, mid: &KernelK, cpu_id: CpuId, iova: VAddr, range: usize, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(iova) || iova >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(iova, range)),
        {
            let cpu = pre.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let container = pre.ctn_mp.spec_index(thread.view().owning_ctn);
            let process = pre.prc_mp.spec_index(thread.view().owning_prc);
            let held_container = mid.ctn_mp.spec_index(thread.view().owning_ctn);
            let mid_process = mid.prc_mp.spec_index(thread.view().owning_prc);
            let mid_thread = mid.thrd_mp.spec_index(thrd_ptr);
            let table = mid.it_mp.spec_index(mid_process.view().it_ptr->Some_0).view();
            let iova_range = spec_va_range_4k(iova, range);
            let unblocked = !container.being_killed() && container.write_owner_u() is None;
            let conflict = container.write_owner_u() is Some && container.write_owner_u()->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth);
            let live = unblocked && !held_container.view().zombie && !mid_process.being_killed() && !mid_thread.being_killed() && !mid_process.view().zombie;
            let mapped = spec_v2l4index(iova) >= mid.dflt_pt.view().kernel_l4_end && forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < range
                ==> table.mapping_4k().dom().contains(iova_range.view()[j]) && table.mapping_4k()[iova_range.view()[j]].present;
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> pre.thrd_mp.dom().contains(thrd_ptr) && pre.prc_mp.dom().contains(thread.view().owning_prc) && pre.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& !(ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict)
                ==> mid.thrd_mp.dom().contains(thrd_ptr) && mid.prc_mp.dom().contains(thread.view().owning_prc) && mid.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& ret is ErrorContainerKilled ==> container.being_killed()
            &&& ret is ErrorContainerLockOrderConflict ==> !container.being_killed() && conflict
            &&& ret is ErrorContainerZombie ==> unblocked && held_container.view().zombie
            &&& ret is ErrorProcessKilled ==> unblocked && !held_container.view().zombie && mid_process.being_killed()
            &&& ret is ErrorThreadKilled ==> unblocked && !held_container.view().zombie && !mid_process.being_killed() && mid_thread.being_killed()
            &&& ret is ErrorPciNoIommuTable ==> live && mid_process.view().it_ptr is None
            &&& (ret is Success || ret is ErrorIommuIovaNotMapped)
                ==> live && mid_process.view().it_ptr is Some && mid.it_mp.dom().contains(mid_process.view().it_ptr->Some_0) && table.leaves_present()
            &&& ret is Success ==> mapped
            &&& ret is ErrorIommuIovaNotMapped ==> !mapped
            &&& ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is ErrorContainerZombie || ret is ErrorProcessKilled || ret is ErrorThreadKilled
                || ret is ErrorPciNoIommuTable || ret is Success || ret is ErrorIommuIovaNotMapped
        },
    ensures
        iommu_unmap_4k_syscall_result(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*mid), cpu_id, iova, range) == ret,
{
    let c = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let thread = pre.thrd_mp.spec_index(c.current_thrd->Some_0).view();
    kernel_cpu_projection_at(pre, cpu_id); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(mid);
    if !(ret is CpuIdle) {
        kernel_cpu_thread_projection_at(pre, cpu_id, thread.owning_prc, c.current_thrd->Some_0, None); kernel_container_projection_at(pre, thread.owning_ctn);
        kernel_process_projection_at(pre, thread.owning_prc);
    }
    if !(ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict) {
        kernel_thread_projection_at(mid, c.current_thrd->Some_0); kernel_container_projection_at(mid, thread.owning_ctn); kernel_process_projection_at(mid, thread.owning_prc);
        if ret is Success || ret is ErrorIommuIovaNotMapped { kernel_iommu_table_mappings_projection_at(mid, thread.owning_prc); }
    }
}

/// Hiding the next iova of the recorded range and advancing the progress is a leaf step on `pre`/`post`.
pub(super) proof fn iommu_unmap_4k_leaf_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iova: VAddr)
    requires
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let progress = thread.syscall_progress->Some_0;
            &&& iommu_unmap_4k_table_locked(pre, cpu_id)
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& thread.owning_prc == prc_ptr
            &&& thread.syscall_progress is Some
            &&& progress is IommuUnmap4k
            &&& progress->IommuUnmap4k_unmapped < progress->IommuUnmap4k_iova_range.len
            &&& !progress->IommuUnmap4k_flushed
            &&& progress->IommuUnmap4k_iova_range.view()[progress->IommuUnmap4k_unmapped as int] == iova
            &&& process.it->Some_0.mapping_4k.dom().contains(iova)
            &&& post == (KernelU {
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                    syscall_progress: Some(SyscallProgress::IommuUnmap4k {
                        iova_range: progress->IommuUnmap4k_iova_range, unmapped: (progress->IommuUnmap4k_unmapped + 1) as usize, flushed: false,
                    }),
                    ..thread
                }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    it: Some(PageTableU { mapping_4k: process.it->Some_0.mapping_4k.remove(iova), ..process.it->Some_0 }), ..process
                }),
                ..pre
            })
        },
    ensures
        iommu_unmap_4k_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); reveal(iommu_unmap_4k_middle_step); }

/// Invalidating only the IOTLB domain of the process's IOMMU table to what it may cache, or nothing when it has no DID, and
/// recording the flush after the last hidden iova is the flush step on `pre`/`post`.
pub(super) proof fn iommu_unmap_4k_flush_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        {
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let did = pre.prc_mp.spec_index(thread.owning_prc).it->Some_0.did;
            let progress = thread.syscall_progress->Some_0;
            &&& iommu_unmap_4k_table_locked(pre, cpu_id)
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& thread.syscall_progress is Some
            &&& progress is IommuUnmap4k
            &&& progress->IommuUnmap4k_unmapped == progress->IommuUnmap4k_iova_range.len
            &&& !progress->IommuUnmap4k_flushed
            &&& did matches Some(d) ==> iommu_tlb_subset_of_cacheable_u(post, d, post.iommu_tlb[d])
            &&& post == (KernelU {
                iommu_tlb: match did { Some(d) => pre.iommu_tlb.insert(d, post.iommu_tlb[d]), None => pre.iommu_tlb },
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                    syscall_progress: Some(SyscallProgress::IommuUnmap4k { iova_range: progress->IommuUnmap4k_iova_range, unmapped: progress->IommuUnmap4k_unmapped, flushed: true }),
                    ..thread
                }),
                ..pre
            })
        },
    ensures
        iommu_unmap_4k_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); reveal(iommu_unmap_4k_middle_step); }

/// The enter step pushed after the container lock step is the partial trace after entering.
pub(super) proof fn iommu_unmap_4k_trace_enter_step(before: Seq<KernelStep>, trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, iova_range: VaRange4k)
    requires
        before.len() == 1,
        container_lock_step_pre(before[0].old_u, cpu_id),
        container_lock_step(before[0].old_u, before[0].new_u, cpu_id),
        trace == before.push(KernelStep { old_u: pre, new_u: post }),
        iommu_unmap_4k_enter_step_pre(pre, cpu_id, iova_range),
        iommu_unmap_4k_enter_step(pre, post, cpu_id, iova_range),
    ensures
        iommu_unmap_4k_partial_trace(trace, cpu_id, iova_range),
{ reveal(iommu_unmap_4k_partial_trace); }

/// Middle steps appended after the partial trace `before` extend it.
pub(super) proof fn iommu_unmap_4k_trace_middle_steps(before: Seq<KernelStep>, after: Seq<KernelStep>, cpu_id: CpuId, iova_range: VaRange4k)
    requires
        iommu_unmap_4k_partial_trace(before, cpu_id, iova_range),
        before.len() <= after.len(),
        forall|j: int| #![trigger after[j]] 0 <= j < before.len() ==> after[j] == before[j],
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> iommu_unmap_4k_middle_step(after[j], cpu_id),
    ensures
        iommu_unmap_4k_partial_trace(after, cpu_id, iova_range),
{ reveal(iommu_unmap_4k_partial_trace); }

/// The exit step pushed after the partial trace completes the syscall trace.
pub(super) proof fn iommu_unmap_4k_trace_exit_step(before: Seq<KernelStep>, trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, iova: VAddr, range: usize)
    requires
        iommu_unmap_4k_partial_trace(before, cpu_id, spec_va_range_4k(iova, range)),
        range + 3 <= before.len() <= range + MAX_CONTAINER_TREE_DEPTH + 4,
        trace == before.push(KernelStep { old_u: pre, new_u: post }),
        iommu_unmap_4k_exit_step_pre(pre, cpu_id),
        iommu_unmap_4k_exit_step(pre, post, cpu_id),
    ensures
        iommu_unmap_4k_syscall_trace(trace, cpu_id, iova, range),
{ reveal(iommu_unmap_4k_partial_trace); reveal(iommu_unmap_4k_syscall_trace); }

/// The container lock step from `pre` and the release step from `mid` are the trace of a call rejected after its container
/// lock, whose second section starts from `mid`.
pub(super) proof fn iommu_unmap_4k_trace_rejected(trace: Seq<KernelStep>, pre: KernelU, mid: KernelU, cpu_id: CpuId)
    requires
        trace.len() == 2,
        trace[0].old_u == pre,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, trace[0].new_u, cpu_id),
        trace[1].old_u == mid,
        container_release_step_pre(mid, cpu_id),
        container_release_step(mid, trace[1].new_u, cpu_id),
    ensures
        iommu_unmap_4k_rejected_trace(trace, pre, cpu_id),
        second_section_state(trace, pre) == mid,
{ reveal(iommu_unmap_4k_rejected_trace); }
/// Write-locking the running thread, its process, and the process's IOMMU table, with the cpu and the container held since the
/// container lock step, and recording the first iova from `pre`, the start of the second section of a call whose result over the
/// entry state `entry` and `pre` is `Success`, is the enter step.
pub(super) proof fn iommu_unmap_4k_enter_step_from_k(
    entry: &KernelK, pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    iommu_table_ptr: RwLockPageTableRoot, iova: VAddr, range: usize, resumed: &KernelK,
)
    requires
        container_process_wf(resumed.ctn_mp, resumed.prc_mp),
        process_thread_wf(resumed.prc_mp, resumed.thrd_mp),
        resumed.thrd_mp.dom().contains(thrd_ptr),
        !thread_is_dangling(resumed.thrd_mp.spec_index(thrd_ptr)),
        resumed.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        resumed.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        index_valid(NUM_CPUS, cpu_id),
        iommu_unmap_4k_syscall_result(kernel_k_to_kernel_u(*entry), kernel_k_to_kernel_u(*pre), cpu_id, iova, range) is Success,
        entry.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        entry.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        spec_va_range_4k(iova, range).wf(),
        *post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, it_mp: post.it_mp, ..*pre }),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        pre.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        !pre.prc_mp.spec_index(prc_ptr).locked(),
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).view() == pre.prc_mp.spec_index(prc_ptr).view(),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == pre.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == pre.prc_mp.spec_index(prc_ptr).being_killed(),
        post.prc_mp.spec_index(prc_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).locked(),
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range: spec_va_range_4k(iova, range), unmapped: 0, flushed: false }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        !pre.it_mp.spec_index(iommu_table_ptr).locked(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
        post.it_mp.spec_index(iommu_table_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
    ensures
        !resumed.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        iommu_unmap_4k_enter_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, spec_va_range_4k(iova, range)),
        iommu_unmap_4k_enter_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, spec_va_range_4k(iova, range)),
{
    assert(!resumed.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()) by { process_thread_wf_thread_at(resumed.prc_mp, resumed.thrd_mp, thrd_ptr); container_process_wf_process_at(resumed.ctn_mp, resumed.prc_mp, prc_ptr); };
    reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step);
    thread_cpu_wf_cpu_at(pre.thrd_mp, pre.cpu_arr, cpu_id);
    kernel_cpu_container_process_thread_iommu_table_lock_states_and_progress_changed_implies_u_step(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table_ptr);
    kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id); kernel_cpu_thread_projection_at(pre, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_thread_projection_at(pre, thrd_ptr); kernel_process_projection_at(pre, prc_ptr); kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr);
    kernel_cpu_projection_at(entry, cpu_id); kernel_thread_projection_at(entry, thrd_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let pre_u = kernel_k_to_kernel_u(*pre);
    assert(pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] })
        =~= pre_u.cpu_arr);
    assert(pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        lock_state: post.ctn_mp.spec_index(ctn_ptr).lock_state_u(), write_owner: post.ctn_mp.spec_index(ctn_ptr).write_owner_u(), ..pre_u.ctn_mp.spec_index(ctn_ptr)
    }) =~= pre_u.ctn_mp);
}

/// Advancing the progress past iova `iova` and then clearing its present leaf in the write-held IOMMU table under the
/// IOMMU-unmap locks is one leaf step from `pre` to `post`.
pub(super) proof fn iommu_unmap_4k_leaf_step_from_k(
    pre: &KernelK, mid: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    iommu_table_ptr: RwLockPageTableRoot, iova_range: VaRange4k, unmapped: usize,
)
    requires
        process_objects_wf(pre.prc_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is Write, pre.cpu_arr.spec_index(cpu_id).value.locking_thread()->Write_thrd_id == cpu_id,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        unmapped < iova_range.len,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped, flushed: false }),
        *mid == (KernelK { thrd_mp: mid.thrd_mp, ..*pre }),
        mid.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        mid.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: mid.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        mid.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: (unmapped + 1) as usize, flushed: false }),
        mid.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        mid.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        *post == (KernelK { it_mp: post.it_mp, ..*mid }),
        post.it_mp.unchanged_except(&mid.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).locking_thread() == mid.it_mp.spec_index(iommu_table_ptr).locking_thread(),
        post.it_mp.spec_index(iommu_table_ptr).view().prc_ptr == mid.it_mp.spec_index(iommu_table_ptr).view().prc_ptr,
        mid.it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(iova_range.view()[unmapped as int]),
        mid.it_mp.spec_index(iommu_table_ptr).view().mapping_4k()[iova_range.view()[unmapped as int]].present,
        post.it_mp.spec_index(iommu_table_ptr).view().mapping_4k() == mid.it_mp.spec_index(iommu_table_ptr).view().mapping_4k().insert(iova_range.view()[unmapped as int],
            MapEntry { present: false, ..mid.it_mp.spec_index(iommu_table_ptr).view().mapping_4k()[iova_range.view()[unmapped as int]] }),
        post.it_mp.spec_index(iommu_table_ptr).view().did == mid.it_mp.spec_index(iommu_table_ptr).view().did,
    ensures
        iommu_unmap_4k_middle_step(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }, cpu_id),
{
    let iova = iova_range.view()[unmapped as int];
    process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, prc_ptr);
    kernel_thread_syscall_progress_changed_implies_u_step(pre, mid, thrd_ptr);
    kernel_iommu_table_4k_present_cleared_implies_u_step(mid, post, iommu_table_ptr, iova);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr);
    kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(mid, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr); kernel_iommu_table_mappings_projection_at(pre, prc_ptr);
    iommu_unmap_4k_leaf_step_from_u(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, prc_ptr, thrd_ptr, iova);
}

/// Invalidating the IOTLB domain of the write-held IOMMU table, if it has one, and then recording the flush after the last
/// hidden iova under the IOMMU-unmap locks is the flush step from `pre` to `post`.
pub(super) proof fn iommu_unmap_4k_flush_step_from_k(
    pre: &KernelK, mid: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    iommu_table_ptr: RwLockPageTableRoot, iova_range: VaRange4k,
)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is Write, pre.cpu_arr.spec_index(cpu_id).value.locking_thread()->Write_thrd_id == cpu_id,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: iova_range.len, flushed: false }),
        pre.iommu_tlb.inv(),
        mid.iommu_tlb.inv(),
        mid.inv(),
        *mid == (KernelK { iommu_tlb: mid.iommu_tlb, ..*pre }),
        pre.it_mp.spec_index(iommu_table_ptr).view().did matches Some(did) ==> {
            &&& mid.iommu_tlb.view() == pre.iommu_tlb.view().insert(did, mid.iommu_tlb.spec_index(did))
            &&& iommu_tlb_subset_of_cacheable(*mid, did, mid.iommu_tlb.spec_index(did))
        },
        pre.it_mp.spec_index(iommu_table_ptr).view().did is None ==> mid.iommu_tlb == pre.iommu_tlb,
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*mid }),
        post.thrd_mp.unchanged_except(&mid.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..mid.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: iova_range.len, flushed: true }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == mid.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == mid.thrd_mp.spec_index(thrd_ptr).locking_thread(),
    ensures
        iommu_unmap_4k_middle_step(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }, cpu_id),
{
    process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, prc_ptr);
    if let Some(did) = pre.it_mp.spec_index(iommu_table_ptr).view().did {
        assert(mid.iommu_tlb.view().dom().contains(did) ==> vtd_domain_id_valid(did)) by { reveal(IommuTLB::inv); };
        kernel_iommu_tlb_domain_invalidated_implies_u_step(pre, mid, did);
        iommu_tlb_subset_of_cacheable_implies_iommu_tlb_subset_of_cacheable_u(mid, did, mid.iommu_tlb.spec_index(did));
    }
    kernel_thread_syscall_progress_changed_implies_u_step(mid, post, thrd_ptr);
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_thread_projection_at(pre, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr); kernel_iommu_table_mappings_projection_at(pre, prc_ptr);
    iommu_unmap_4k_flush_step_from_u(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, thrd_ptr);
}

/// Clearing progress and unlocking the container, the IOMMU table, the running thread, its process, and the cpu after the
/// recorded flush is the exit step.
pub(super) proof fn iommu_unmap_4k_exit_step_from_k(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        index_valid(NUM_CPUS, cpu_id),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.it_mp.dom().contains(iommu_table_ptr),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, it_mp: post.it_mp, ..*pre }),
        pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is Write, pre.cpu_arr.spec_index(cpu_id).value.locking_thread()->Write_thrd_id == cpu_id,
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).view().view().view().state)),
        !(pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.killer_info() == pre.cpu_arr.spec_index(cpu_id).value.killer_info(),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).view() == pre.prc_mp.spec_index(prc_ptr).view(),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == pre.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == pre.prc_mp.spec_index(prc_ptr).being_killed(),
        post.prc_mp.spec_index(prc_ptr).locking_thread() is None,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0 is IommuUnmap4k,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->IommuUnmap4k_unmapped == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->IommuUnmap4k_iova_range.len,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->IommuUnmap4k_flushed,
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        pre.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
        post.it_mp.spec_index(iommu_table_ptr).locking_thread() is None,
    ensures
        iommu_unmap_4k_exit_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        iommu_unmap_4k_exit_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step);
    kernel_cpu_container_process_thread_iommu_table_lock_states_and_progress_changed_implies_u_step(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table_ptr);
    kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_thread_projection_at(pre, cpu_id, prc_ptr, thrd_ptr, None);
    kernel_thread_projection_at(pre, thrd_ptr); kernel_process_projection_at(pre, prc_ptr); kernel_container_projection_at(pre, ctn_ptr);
}
/// The 4K quota refund steps that `refund_unmap_4k_quota` appended under the IOMMU-unmap context locks after the recorded
/// flush, which credit the thread's container only with the thread's direct pending amount and only when it would take the
/// thread's quota past the cap, extend the partial trace `before`.
pub(super) proof fn iommu_unmap_4k_trace_refund_steps(
    before: Seq<KernelStep>, after: Seq<KernelStep>, krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, iova_range: VaRange4k,
)
    requires
        iommu_unmap_4k_partial_trace(before, cpu_id, iova_range),
        before.len() <= after.len(),
        forall|j: int| #![trigger after[j]] #![trigger before[j]] 0 <= j < before.len() ==> after[j] == before[j],
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: iova_range.len, flushed: true }),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn, TypedLockMode::Write),
        krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() == 0
            || krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k + krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() > THREAD_QUOTA_4K_REFUND_CAP,
        forall|j: int| #![trigger after[j]] before.len() <= j < after.len() ==> {
            let old_u = after[j].old_u;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
            &&& kernel_u_container_quota_4k_increased(old_u, after[j].new_u, thread.owning_ctn)
            &&& old_u.cpu_arr[lctx.cpu_id() as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() })
            &&& old_u.cpu_arr[lctx.cpu_id() as int].current_thrd == krnl.cpu_arr.spec_index(lctx.cpu_id()).view().view().view().current_thrd
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[thrd_ptr].owning_ctn == thread.owning_ctn
            &&& old_u.thrd_mp[thrd_ptr].owning_prc == thread.owning_prc
            &&& old_u.thrd_mp[thrd_ptr].syscall_progress == thread.syscall_progress.view()
            &&& old_u.thrd_mp[thrd_ptr].quota_4k == thread.quota_4k
            &&& after[j].new_u.ctn_mp[thread.owning_ctn] != old_u.ctn_mp[thread.owning_ctn]
                ==> 0 < thread.direct_free_quota_pending_4k.view() && after[j].new_u.ctn_mp[thread.owning_ctn].quota_4k == old_u.ctn_mp[thread.owning_ctn].quota_4k + thread.direct_free_quota_pending_4k.view()
            &&& old_u.prc_mp.dom().contains(thread.owning_prc)
            &&& old_u.prc_mp[thread.owning_prc].lock_state is WriteLocked
            &&& typed_lock_map_contains_mode(lctx.container_lock_map(), thread.owning_ctn, TypedLockMode::Write) ==> {
                &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
                &&& old_u.ctn_mp[thread.owning_ctn].lock_state is WriteLocked
            }
        },
    ensures
        iommu_unmap_4k_partial_trace(after, cpu_id, iova_range),
{
    reveal(iommu_unmap_4k_partial_trace); reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_middle_step); reveal(iommu_unmap_4k_refund_step);
}

/// Moving the direct pending 4K quota of the running thread `thrd_ptr` into its 4K quota, which stays at most
/// `THREAD_QUOTA_4K_REFUND_CAP`, from `pre` to `post` under the IOMMU-unmap context locks after the recorded flush extends the
/// partial trace `before` by one refund step.
pub(super) proof fn iommu_unmap_4k_thread_refund_step_from_k(
    before: Seq<KernelStep>, after: Seq<KernelStep>, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, iova_range: VaRange4k,
)
    requires
        iommu_unmap_4k_partial_trace(before, cpu_id, iova_range),
        after == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: iova_range.len, flushed: true }),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            direct_free_quota_pending_4k: post.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k < post.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= THREAD_QUOTA_4K_REFUND_CAP,
    ensures
        iommu_unmap_4k_partial_trace(after, cpu_id, iova_range),
{
    reveal(iommu_unmap_4k_partial_trace); reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_middle_step); reveal(iommu_unmap_4k_refund_step);
    write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(pre, thrd_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, ..pre_u.thrd_mp[thrd_ptr] }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
} // verus!
