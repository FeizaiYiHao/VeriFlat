use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn iommu_map_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    match label {
        StepLabel::IommuMap4kDirectory => StepChoice::Directory(new_u.thrd_mp[thrd_ptr].syscall_progress->Some_0, Map::empty()),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn iommu_map_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering IOMMU map on a cpu of `a` locks only objects of `a`.
pub proof fn iommu_map_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va_range: VaRange4k, iova_range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_enter_step_pre(old_u, cpu_id, va_range, iova_range),
        iommu_map_4k_enter_step(old_u, new_u, cpu_id, va_range, iova_range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same IOMMU map entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_map_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    va_range: VaRange4k, iova_range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_map_4k_enter_step_pre(u1, cpu_id, va_range, iova_range), iommu_map_4k_enter_step(u1, n1, cpu_id, va_range, iova_range),
        iommu_map_4k_enter_step_pre(u2, cpu_id, va_range, iova_range), iommu_map_4k_enter_step(u2, n2, cpu_id, va_range, iova_range),
        step_choice(StepLabel::IommuMap4kEnter { va_range, iova_range }, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuMap4kEnter { va_range, iova_range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuMap4kEnter { va_range, iova_range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let progress = SyscallProgress::IommuMap4k { va_range, iova_range, mapped: 0, directory: Map4kDirectory::None };
        let windows = pagetable_window_locks_after_locking_range(pagetable.pt_window_locks, va_range, cpu_id);
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(progress), ..thread }),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                lock_state: locked, pt: Some(PageTableU { lock_state: pagetable.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pagetable }),
                it: Some(PageTableU { lock_state: locked, ..process.it->Some_0 }), ..process
            }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `iommu_map_4k_enter_step_lr` preserves isolation.
pub proof fn iommu_map_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va_range: VaRange4k, iova_range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_enter_step_pre(old_u, cpu_id, va_range, iova_range),
        iommu_map_4k_enter_step(old_u, new_u, cpu_id, va_range, iova_range),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU directory step on a cpu of `a` changes only its running thread.
pub proof fn iommu_map_4k_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_directory_step_pre(old_u, cpu_id),
        iommu_map_4k_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same IOMMU directory step, taken by a cpu of `b` in both states and recording the same directory
/// level, give equal views of `b` afterwards.
pub proof fn iommu_map_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_map_4k_directory_step_pre(u1, cpu_id), iommu_map_4k_directory_step(u1, n1, cpu_id),
        iommu_map_4k_directory_step_pre(u2, cpu_id), iommu_map_4k_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuMap4kDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuMap4kDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuMap4kDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(choice->Directory_0), ..thread }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::IommuMap4kDirectory, u1, n1, cpu_id, b))) by {
        reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::IommuMap4kDirectory, u2, n2, cpu_id, b))) by {
        reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `iommu_map_4k_directory_step_lr` preserves isolation.
pub proof fn iommu_map_4k_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_directory_step_pre(old_u, cpu_id),
        iommu_map_4k_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU map leaf on a cpu of `a` adds one IOMMU mapping to a process of `a`.
pub proof fn iommu_map_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_leaf_step_pre(old_u, cpu_id),
        iommu_map_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `iommu_map_4k_leaf` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn iommu_map_4k_leaf_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.it->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view()[progress->IommuMap4k_mapped as int];
    let iova = progress->IommuMap4k_iova_range.view()[progress->IommuMap4k_mapped as int];
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: iommu_map_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            it: Some(PageTableU { mapping_4k: table.mapping_4k.insert(iova, process.pt->Some_0.mapping_4k[va]), ..table }), ..process
        }), ..v
    }
}

/// The view of `b` after a `iommu_map_4k_leaf` step on a cpu of `b` is `iommu_map_4k_leaf_post_view` of its view before.
pub proof fn iommu_map_4k_leaf_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_map_4k_leaf_step_pre(u, cpu_id), iommu_map_4k_leaf_step(u, n, cpu_id),
    ensures domain_view(n, b) == iommu_map_4k_leaf_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= iommu_map_4k_leaf_post_view(domain_view(u, b), cpu_id)) by { reveal(iommu_map_4k_leaf_post_view); reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same IOMMU map leaf, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the new
/// IOMMU entry is the page-table entry of the same process.
pub proof fn iommu_map_4k_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_map_4k_leaf_step_pre(u1, cpu_id), iommu_map_4k_leaf_step(u1, n1, cpu_id),
        iommu_map_4k_leaf_step_pre(u2, cpu_id), iommu_map_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuMap4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuMap4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuMap4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_map_4k_leaf_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    iommu_map_4k_leaf_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `iommu_map_4k_leaf_step_lr` preserves isolation: the new IOMMU entry is the page-table entry of the same
/// process of `a` for the next va.
pub proof fn iommu_map_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_leaf_step_pre(old_u, cpu_id),
        iommu_map_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let thread = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0];
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view()[progress->IommuMap4k_mapped as int];
    reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let entry = old_u.prc_mp[thread.owning_prc].pt->Some_0.mapping_4k[va];
    assert(memory_view(old_u, a).pt_4k.dom().contains((thread.owning_prc, va)) && memory_view(old_u, a).pt_4k[(thread.owning_prc, va)] == entry.addr);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Exiting IOMMU map on a cpu of `a` unlocks only objects of `a`.
pub proof fn iommu_map_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_exit_step_pre(old_u, cpu_id),
        iommu_map_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `iommu_map_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn iommu_map_4k_exit_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let pagetable = process.pt->Some_0;
    let windows = pagetable_window_locks_after_unlocking_range(pagetable.pt_window_locks, thread.syscall_progress->Some_0->IommuMap4k_va_range);
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::Unlocked, pt: Some(PageTableU { lock_state: pagetable.lock_state.without_reader(cpu_id), pt_window_locks: windows, ..pagetable }),
            it: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.it->Some_0 }), ..process
        }), ..v
    }
}

/// The view of `b` after a `iommu_map_4k_exit` step on a cpu of `b` is `iommu_map_4k_exit_post_view` of its view before.
pub proof fn iommu_map_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_map_4k_exit_step_pre(u, cpu_id), iommu_map_4k_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == iommu_map_4k_exit_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= iommu_map_4k_exit_post_view(domain_view(u, b), cpu_id)) by { reveal(iommu_map_4k_exit_post_view); reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same IOMMU map exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_map_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_map_4k_exit_step_pre(u1, cpu_id), iommu_map_4k_exit_step(u1, n1, cpu_id),
        iommu_map_4k_exit_step_pre(u2, cpu_id), iommu_map_4k_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuMap4kExit, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuMap4kExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuMap4kExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_map_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    iommu_map_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `iommu_map_4k_exit_step_lr` preserves isolation.
pub proof fn iommu_map_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_exit_step_pre(old_u, cpu_id),
        iommu_map_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K IOMMU map result of a running cpu of `b` reads only the view of `b`.
pub proof fn iommu_map_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, iova: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures iommu_map_4k_syscall_result(u1, cpu_id, va, iova, range) == iommu_map_4k_syscall_result(u2, cpu_id, va, iova, range),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
    iommu_map_4k_result_reads_equal_implies_equal_results(u1, u2, cpu_id, va, iova, range, b);
}

/// The result part of `iommu_map_4k_syscall_result_oc`: the result reads only the running cpu, its thread, and the thread's process,
/// which the view of `b` holds equal in both states.
proof fn iommu_map_4k_result_reads_equal_implies_equal_results(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, iova: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
            &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
        }),
    ensures iommu_map_4k_syscall_result(u1, cpu_id, va, iova, range) == iommu_map_4k_syscall_result(u2, cpu_id, va, iova, range),
{}
} // verus!
