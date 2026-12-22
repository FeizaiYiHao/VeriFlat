use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn unmap_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::Unmap4kRefund => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn unmap_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering unmap on a cpu of `a` locks only objects of `a`.
pub proof fn unmap_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same unmap entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_enter_step_pre(u1, cpu_id, range), unmap_4k_enter_step(u1, n1, cpu_id, range),
        unmap_4k_enter_step_pre(u2, cpu_id, range), unmap_4k_enter_step(u2, n2, cpu_id, range),
        step_choice(StepLabel::Unmap4kEnter { range }, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kEnter { range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kEnter { range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let windows = pagetable_window_locks_after_locking_range(table.pt_window_locks, range, cpu_id);
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: table.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..table }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::Unmap4k { range, unmapped: 0, flushed: false }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_4k_enter_step_lr` preserves isolation.
pub proof fn unmap_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An unmap leaf on a cpu of `a` removes the next recorded mapping of a process of `a`.
pub proof fn unmap_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_leaf_step_pre(old_u, cpu_id),
        unmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same unmap leaf, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_4k_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_leaf_step_pre(u1, cpu_id), unmap_4k_leaf_step(u1, n1, cpu_id),
        unmap_4k_leaf_step_pre(u2, cpu_id), unmap_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::Unmap4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let progress = thread.syscall_progress->Some_0;
        let range = progress->Unmap4k_range;
        let unmapped = progress->Unmap4k_unmapped;
        DomainView {
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { mapping_4k: table.mapping_4k.remove(range.view()[unmapped as int]), ..table }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::Unmap4k { range, unmapped: (unmapped + 1) as usize, flushed: false }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_4k_leaf_step_lr` preserves isolation.
pub proof fn unmap_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_leaf_step_pre(old_u, cpu_id),
        unmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}


/// An unmap TLB flush on a cpu of `a` read-locks the cpu set of a container of `a` and changes only cpu TLBs, which no
/// domain view contains.
pub proof fn unmap_4k_tlb_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `unmap_4k_tlb_flush` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_4k_tlb_flush_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let ctn_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
    DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { cpu_set_lock: v.containers[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..v.containers[ctn_ptr] }), ..v }
}

/// The view of `b` after a `unmap_4k_tlb_flush` step on a cpu of `b` is `unmap_4k_tlb_flush_post_view` of its view before.
pub proof fn unmap_4k_tlb_flush_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_4k_flush_step_pre(u, cpu_id), TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range.len,
        current_process_tlb_flush_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_4k_tlb_flush_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= unmap_4k_tlb_flush_post_view(domain_view(u, b), cpu_id)) by { reveal(unmap_4k_tlb_flush_post_view); reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same unmap TLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_4k_tlb_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_flush_step_pre(u1, cpu_id), TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range.len,
        current_process_tlb_flush_step(u1, n1, cpu_id),
        unmap_4k_flush_step_pre(u2, cpu_id), TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range.len,
        current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::Unmap4kTlbFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kTlbFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kTlbFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_4k_tlb_flush_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_4k_tlb_flush_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_4k_tlb_flush_step_lr` preserves isolation.
pub proof fn unmap_4k_tlb_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An unmap per-address TLB flush on a cpu of `a` read-locks the cpu set of a container of `a` and changes only cpu TLBs, which no domain view contains.
pub proof fn unmap_4k_tlb_va_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        current_process_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same unmap per-address TLB flush, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn unmap_4k_tlb_va_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let range = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range;
            &&& unmap_4k_flush_step_pre(u1, cpu_id)
            &&& range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K
            &&& current_process_tlb_va_flush_step(u1, n1, cpu_id, range.start, range.len, false)
        }),
        ({
            let range = u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range;
            &&& unmap_4k_flush_step_pre(u2, cpu_id)
            &&& range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K
            &&& current_process_tlb_va_flush_step(u2, n2, cpu_id, range.start, range.len, false)
        }),
        step_choice(StepLabel::Unmap4kTlbVaFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kTlbVaFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kTlbVaFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn_ptr = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
        DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { cpu_set_lock: v.containers[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..v.containers[ctn_ptr] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `unmap_4k_tlb_va_flush_step_lr` preserves isolation.
pub proof fn unmap_4k_tlb_va_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        current_process_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the unmap flush on a cpu of `a` changes only its running thread and the cpu-set lock mode of its container.
pub proof fn unmap_4k_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        unmap_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same recorded unmap flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_4k_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_flush_step_pre(u1, cpu_id), unmap_4k_record_flush_step(u1, n1, cpu_id),
        unmap_4k_flush_step_pre(u2, cpu_id), unmap_4k_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::Unmap4kFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let progress = thread.syscall_progress->Some_0;
        let container = v.containers[thread.owning_ctn];
        DomainView {
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }),
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::Unmap4k { range: progress->Unmap4k_range, unmapped: progress->Unmap4k_unmapped, flushed: true }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_4k_flushed_step_lr` preserves isolation.
pub proof fn unmap_4k_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_flush_step_pre(old_u, cpu_id),
        unmap_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An unmap quota refund on a cpu of `a` raises the quota of a container of `a`, of an ancestor of `a`, or of the running
/// thread of `a`, none of which lies in `b`.
pub proof fn unmap_4k_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after a `unmap_4k_refund` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_4k_refund_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    DomainView {
    containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU { quota_4k: choice->Quotas_0[c].0, ..v.containers[c] }),
    threads: v.threads.insert(v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0, choice->Quotas_1->Some_0), ..v
    }
}

/// The view of `b` after a `unmap_4k_refund` step on a cpu of `b` is `unmap_4k_refund_post_view` of its view before.
pub proof fn unmap_4k_refund_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_4k_refund_step_pre(u, cpu_id), unmap_4k_refund_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Unmap4kRefund, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= unmap_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Unmap4kRefund, u, n, cpu_id, b))) by { reveal(unmap_4k_refund_post_view); reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same unmap refund step, taken by a cpu of `b` in both states and leaving the same quotas to the
/// containers of `b` and the same running thread, give equal views of `b` afterwards.
pub proof fn unmap_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_refund_step_pre(u1, cpu_id), unmap_4k_refund_step(u1, n1, cpu_id),
        unmap_4k_refund_step_pre(u2, cpu_id), unmap_4k_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::Unmap4kRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_4k_refund_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_4k_refund_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_4k_refund_step_lr` preserves isolation.
pub proof fn unmap_4k_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Exiting unmap on a cpu of `a` unlocks only objects of `a`.
pub proof fn unmap_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `unmap_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_4k_exit_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    let windows = pagetable_window_locks_after_unlocking_range(table.pt_window_locks, thread.syscall_progress->Some_0->Unmap4k_range);
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: table.lock_state.without_reader(cpu_id), pt_window_locks: windows, ..table }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
    }
}

/// The view of `b` after a `unmap_4k_exit` step on a cpu of `b` is `unmap_4k_exit_post_view` of its view before.
pub proof fn unmap_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_4k_refund_step_pre(u, cpu_id), unmap_4k_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_4k_exit_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= unmap_4k_exit_post_view(domain_view(u, b), cpu_id)) by { reveal(unmap_4k_exit_post_view); reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same unmap exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_4k_refund_step_pre(u1, cpu_id), unmap_4k_exit_step(u1, n1, cpu_id),
        unmap_4k_refund_step_pre(u2, cpu_id), unmap_4k_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::Unmap4kExit, u1, n1, cpu_id, b) == step_choice(StepLabel::Unmap4kExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Unmap4kExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_4k_exit_step_lr` preserves isolation.
pub proof fn unmap_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K unmap result of a running cpu of `b` reads only the view of `b`.
pub proof fn unmap_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures unmap_4k_syscall_result(u1, cpu_id, va, range) == unmap_4k_syscall_result(u2, cpu_id, va, range),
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
}
} // verus!
