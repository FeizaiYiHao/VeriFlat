use vstd::prelude::*;
use crate::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn iommu_unmap_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::IommuUnmap4kRefund => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn iommu_unmap_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering IOMMU unmap on a cpu of `a`, which holds the cpu and its container since the container lock step, locks only objects
/// of `a`.
pub proof fn iommu_unmap_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, iova_range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_enter_step_pre(old_u, cpu_id, iova_range),
        iommu_unmap_4k_enter_step(old_u, new_u, cpu_id, iova_range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after an `iommu_unmap_4k_enter` step on a cpu of `b`: the running process, its IOMMU table and the running
/// thread are write-locked, the thread records the call's progress.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_enter_post_view(v: DomainView, cpu_id: CpuId, iova_range: VaRange4k) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let locked = LockStateU::WriteLocked { writer: cpu_id };
    let progress = SyscallProgress::IommuUnmap4k { iova_range, unmapped: 0, flushed: false };
    DomainView {
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            lock_state: locked, it: Some(PageTableU { lock_state: locked, ..process.it->Some_0 }), ..process
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(progress), ..thread }), ..v
    }
}

/// The view of `b` after an `iommu_unmap_4k_enter` step on a cpu of `b` is `iommu_unmap_4k_enter_post_view` of its view before.
pub proof fn iommu_unmap_4k_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, iova_range: VaRange4k,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_unmap_4k_enter_step_pre(u, cpu_id, iova_range), iommu_unmap_4k_enter_step(u, n, cpu_id, iova_range),
    ensures domain_view(n, b) == iommu_unmap_4k_enter_post_view(domain_view(u, b), cpu_id, iova_range),
{
    assert(domain_view(n, b) =~~= iommu_unmap_4k_enter_post_view(domain_view(u, b), cpu_id, iova_range)) by {
        reveal(iommu_unmap_4k_enter_post_view); reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same IOMMU unmap entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_unmap_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    iova_range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_unmap_4k_enter_step_pre(u1, cpu_id, iova_range), iommu_unmap_4k_enter_step(u1, n1, cpu_id, iova_range),
        iommu_unmap_4k_enter_step_pre(u2, cpu_id, iova_range), iommu_unmap_4k_enter_step(u2, n2, cpu_id, iova_range),
        step_choice(StepLabel::IommuUnmap4kEnter { iova_range }, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuUnmap4kEnter { iova_range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuUnmap4kEnter { iova_range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_unmap_4k_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, iova_range, b);
    iommu_unmap_4k_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, iova_range, b);
}

/// The step of `iommu_unmap_4k_enter_step_lr` preserves isolation.
pub proof fn iommu_unmap_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, iova_range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_enter_step_pre(old_u, cpu_id, iova_range),
        iommu_unmap_4k_enter_step(old_u, new_u, cpu_id, iova_range),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU unmap leaf on a cpu of `a` removes one IOMMU mapping of a process of `a`.
pub proof fn iommu_unmap_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_leaf_step_pre(old_u, cpu_id),
        iommu_unmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after an `iommu_unmap_4k_leaf` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_leaf_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.it->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let iova_range = progress->IommuUnmap4k_iova_range;
    let unmapped = progress->IommuUnmap4k_unmapped;
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: (unmapped + 1) as usize, flushed: false }), ..thread }),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            it: Some(PageTableU { mapping_4k: table.mapping_4k.remove(iova_range.view()[unmapped as int]), ..table }), ..process
        }), ..v
    }
}

/// The view of `b` after an `iommu_unmap_4k_leaf` step on a cpu of `b` is `iommu_unmap_4k_leaf_post_view` of its view before.
pub proof fn iommu_unmap_4k_leaf_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_unmap_4k_leaf_step_pre(u, cpu_id), iommu_unmap_4k_leaf_step(u, n, cpu_id),
    ensures domain_view(n, b) == iommu_unmap_4k_leaf_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= iommu_unmap_4k_leaf_post_view(domain_view(u, b), cpu_id)) by { reveal(iommu_unmap_4k_leaf_post_view); reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same IOMMU unmap leaf, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_unmap_4k_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_unmap_4k_leaf_step_pre(u1, cpu_id), iommu_unmap_4k_leaf_step(u1, n1, cpu_id),
        iommu_unmap_4k_leaf_step_pre(u2, cpu_id), iommu_unmap_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuUnmap4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuUnmap4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuUnmap4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_unmap_4k_leaf_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    iommu_unmap_4k_leaf_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `iommu_unmap_4k_leaf_step_lr` preserves isolation.
pub proof fn iommu_unmap_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_leaf_step_pre(old_u, cpu_id),
        iommu_unmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// An IOTLB flush on a cpu of `a` invalidates only the IOTLB domain of its process's IOMMU table, if it has a DID, and
/// records the flush on its running thread; no domain view contains the IOTLB.
pub proof fn iommu_unmap_4k_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_flush_step_pre(old_u, cpu_id),
        iommu_unmap_4k_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same IOTLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_unmap_4k_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_unmap_4k_flush_step_pre(u1, cpu_id), iommu_unmap_4k_flush_step(u1, n1, cpu_id),
        iommu_unmap_4k_flush_step_pre(u2, cpu_id), iommu_unmap_4k_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuUnmap4kFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuUnmap4kFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuUnmap4kFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let progress = thread.syscall_progress->Some_0;
        let flushed = SyscallProgress::IommuUnmap4k { iova_range: progress->IommuUnmap4k_iova_range, unmapped: progress->IommuUnmap4k_unmapped, flushed: true };
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(flushed), ..thread }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `iommu_unmap_4k_flush_step_lr` preserves isolation, which does not read the IOTLB.
pub proof fn iommu_unmap_4k_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_flush_step_pre(old_u, cpu_id),
        iommu_unmap_4k_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU unmap quota refund on a cpu of `a` raises the quota of a container of `a`, of an ancestor of `a`, or of the
/// running thread of `a`, none of which lies in `b`.
pub proof fn iommu_unmap_4k_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_refund_step_pre(old_u, cpu_id),
        iommu_unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after an `iommu_unmap_4k_refund` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_refund_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    DomainView {
    containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU { quota_4k: choice->Quotas_0[c].0, ..v.containers[c] }),
    threads: v.threads.insert(v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0, choice->Quotas_1->Some_0), ..v
    }
}

/// The view of `b` after an `iommu_unmap_4k_refund` step on a cpu of `b` is `iommu_unmap_4k_refund_post_view` of its view before.
pub proof fn iommu_unmap_4k_refund_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_unmap_4k_refund_step_pre(u, cpu_id), iommu_unmap_4k_refund_step(u, n, cpu_id),
    ensures domain_view(n, b) == iommu_unmap_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::IommuUnmap4kRefund, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= iommu_unmap_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::IommuUnmap4kRefund, u, n, cpu_id, b))) by { reveal(iommu_unmap_4k_refund_post_view); reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same IOMMU unmap refund step, taken by a cpu of `b` in both states and leaving the same quotas to the
/// containers of `b` and the same running thread, give equal views of `b` afterwards.
pub proof fn iommu_unmap_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_unmap_4k_refund_step_pre(u1, cpu_id), iommu_unmap_4k_refund_step(u1, n1, cpu_id),
        iommu_unmap_4k_refund_step_pre(u2, cpu_id), iommu_unmap_4k_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuUnmap4kRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuUnmap4kRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuUnmap4kRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_unmap_4k_refund_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    iommu_unmap_4k_refund_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `iommu_unmap_4k_refund_step_lr` preserves isolation.
pub proof fn iommu_unmap_4k_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_refund_step_pre(old_u, cpu_id),
        iommu_unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Exiting IOMMU unmap on a cpu of `a` unlocks only objects of `a`.
pub proof fn iommu_unmap_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_exit_step_pre(old_u, cpu_id),
        iommu_unmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after an `iommu_unmap_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_exit_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        containers: v.containers.insert(thread.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[thread.owning_ctn] }),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::Unlocked, it: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.it->Some_0 }), ..process
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
    }
}

/// The view of `b` after an `iommu_unmap_4k_exit` step on a cpu of `b` is `iommu_unmap_4k_exit_post_view` of its view before.
pub proof fn iommu_unmap_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        iommu_unmap_4k_exit_step_pre(u, cpu_id), iommu_unmap_4k_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == iommu_unmap_4k_exit_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= iommu_unmap_4k_exit_post_view(domain_view(u, b), cpu_id)) by { reveal(iommu_unmap_4k_exit_post_view); reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same IOMMU unmap exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_unmap_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        iommu_unmap_4k_exit_step_pre(u1, cpu_id), iommu_unmap_4k_exit_step(u1, n1, cpu_id),
        iommu_unmap_4k_exit_step_pre(u2, cpu_id), iommu_unmap_4k_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::IommuUnmap4kExit, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuUnmap4kExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuUnmap4kExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    iommu_unmap_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    iommu_unmap_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `iommu_unmap_4k_exit_step_lr` preserves isolation.
pub proof fn iommu_unmap_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_unmap_4k_exit_step_pre(old_u, cpu_id),
        iommu_unmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K IOMMU unmap result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`, the state
/// its second section starts from, in which the cpu still runs the same thread of the same process and container.
pub proof fn iommu_unmap_4k_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, iova: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
            &&& m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures iommu_unmap_4k_syscall_result(u1, m1, cpu_id, iova, range) == iommu_unmap_4k_syscall_result(u2, m2, cpu_id, iova, range),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            let thrd_ptr = cpu.current_thrd->Some_0;
            let thread = u1.thrd_mp[thrd_ptr];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.threads.dom().contains(thrd_ptr) && v1.threads[thrd_ptr] == v2.threads[thrd_ptr]
            &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
            &&& thread.owning_ctn == cpu.owning_ctn && v1.containers.dom().contains(thread.owning_ctn)
            &&& v1.containers[thread.owning_ctn] == v2.containers[thread.owning_ctn]
            &&& w1.threads.dom().contains(thrd_ptr) && w1.threads[thrd_ptr] == w2.threads[thrd_ptr]
            &&& w1.processes.dom().contains(thread.owning_prc) && w1.processes[thread.owning_prc] == w2.processes[thread.owning_prc]
            &&& w1.containers.dom().contains(thread.owning_ctn) && w1.containers[thread.owning_ctn] == w2.containers[thread.owning_ctn]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}
} // verus!
