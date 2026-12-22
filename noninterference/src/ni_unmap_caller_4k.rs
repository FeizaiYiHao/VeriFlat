use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_unmap_caller_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn unmap_caller_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::UnmapCaller4kRefund => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn unmap_caller_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering a caller unmap on a cpu of `a` locks the cpu, its running thread, the caller, and the page table and range windows of the
/// caller's process, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn unmap_caller_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_caller_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same caller-unmap entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_caller_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_enter_step_pre(u1, cpu_id, range), unmap_caller_4k_enter_step(u1, n1, cpu_id, range),
        unmap_caller_4k_enter_step_pre(u2, cpu_id, range), unmap_caller_4k_enter_step(u2, n2, cpu_id, range),
        step_choice(StepLabel::UnmapCaller4kEnter { range }, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kEnter { range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kEnter { range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let caller_ptr = v.threads[thrd_ptr].caller->Some_0;
        let caller = v.threads[caller_ptr];
        let process = v.processes[caller.owning_prc];
        let pt = process.pt->Some_0;
        let windows = pagetable_window_locks_after_locking_range(pt.pt_window_locks, range, cpu_id);
        DomainView {
            processes: v.processes.insert(caller.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: pt.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pt }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::UnmapCaller4k { range, unmapped: 0, flushed: false }), ..v.threads[thrd_ptr]
            }).insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
}

/// The step of `unmap_caller_4k_enter_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_caller_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap leaf on a cpu of `a` removes the next recorded mapping of the process of the running thread's caller, which waits for
/// the reply and so lies with its process in the thread's container, a container of `a`.
pub proof fn unmap_caller_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_leaf_step_pre(old_u, cpu_id),
        unmap_caller_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `unmap_caller_4k_leaf` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_leaf_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let target = v.threads[thread.caller->Some_0].owning_prc;
    let process = v.processes[target];
    let pt = process.pt->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let range = progress->UnmapCaller4k_range;
    let unmapped = progress->UnmapCaller4k_unmapped;
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::UnmapCaller4k { range, unmapped: (unmapped + 1) as usize, flushed: false }), ..thread }),
        processes: v.processes.insert(target, ProcessU { pt: Some(PageTableU { mapping_4k: pt.mapping_4k.remove(range.view()[unmapped as int]), ..pt }), ..process }), ..v
    }
}

/// The view of `b` after a `unmap_caller_4k_leaf` step on a cpu of `b` is `unmap_caller_4k_leaf_post_view` of its view before.
pub proof fn unmap_caller_4k_leaf_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_caller_4k_leaf_step_pre(u, cpu_id), unmap_caller_4k_leaf_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_caller_4k_leaf_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= unmap_caller_4k_leaf_post_view(domain_view(u, b), cpu_id)) by { reveal(unmap_caller_4k_leaf_post_view); reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
}

/// Equal views of `b` and the same caller-unmap leaf, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_caller_4k_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_leaf_step_pre(u1, cpu_id), unmap_caller_4k_leaf_step(u1, n1, cpu_id),
        unmap_caller_4k_leaf_step_pre(u2, cpu_id), unmap_caller_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapCaller4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_caller_4k_leaf_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_caller_4k_leaf_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_caller_4k_leaf_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_leaf_step_pre(old_u, cpu_id),
        unmap_caller_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// A caller-unmap TLB flush on a cpu of `a` read-locks the cpu set of the cpu's container and changes only cpu TLBs, which no domain
/// view contains.
pub proof fn unmap_caller_4k_tlb_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        caller_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_cpu_tlb_pcid_flushed); }

/// The view of `b` after a `unmap_caller_4k_tlb_flush` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_tlb_flush_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let ctn = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
    DomainView { containers: v.containers.insert(ctn, ContainerU { cpu_set_lock: v.containers[ctn].cpu_set_lock.with_reader(cpu_id), ..v.containers[ctn] }), ..v }
}

/// The view of `b` after a `unmap_caller_4k_tlb_flush` step on a cpu of `b` is `unmap_caller_4k_tlb_flush_post_view` of its view before.
pub proof fn unmap_caller_4k_tlb_flush_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_caller_4k_flush_step_pre(u, cpu_id),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u.thrd_mp[u.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range.len,
        caller_process_tlb_flush_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_caller_4k_tlb_flush_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= unmap_caller_4k_tlb_flush_post_view(domain_view(u, b), cpu_id)) by { reveal(unmap_caller_4k_tlb_flush_post_view); reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_cpu_tlb_pcid_flushed); };
}

/// Equal views of `b` and the same caller-unmap TLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards:
/// the step read-locks the cpu set of the running thread's container either way, and the TLB it may clear lies in no view.
pub proof fn unmap_caller_4k_tlb_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_flush_step_pre(u1, cpu_id),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range.len,
        caller_process_tlb_flush_step(u1, n1, cpu_id),
        unmap_caller_4k_flush_step_pre(u2, cpu_id),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range.len,
        caller_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapCaller4kTlbFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kTlbFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kTlbFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_caller_4k_tlb_flush_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_caller_4k_tlb_flush_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_caller_4k_tlb_flush_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_tlb_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        caller_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap per-address TLB flush on a cpu of `a` read-locks the cpu set of the cpu's container and changes only cpu TLBs,
/// which no domain view contains.
pub proof fn unmap_caller_4k_tlb_va_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        caller_process_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same caller-unmap per-address TLB flush, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards: the step read-locks the cpu set of the running thread's container either way, and the TLBs it may flush lie in no view.
pub proof fn unmap_caller_4k_tlb_va_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let range = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range;
            &&& unmap_caller_4k_flush_step_pre(u1, cpu_id)
            &&& range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K
            &&& caller_process_tlb_va_flush_step(u1, n1, cpu_id, range.start, range.len, false)
        }),
        ({
            let range = u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range;
            &&& unmap_caller_4k_flush_step_pre(u2, cpu_id)
            &&& range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K
            &&& caller_process_tlb_va_flush_step(u2, n2, cpu_id, range.start, range.len, false)
        }),
        step_choice(StepLabel::UnmapCaller4kTlbVaFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kTlbVaFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kTlbVaFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].owning_ctn;
        DomainView { containers: v.containers.insert(ctn, ContainerU { cpu_set_lock: v.containers[ctn].cpu_set_lock.with_reader(cpu_id), ..v.containers[ctn] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_caller_4k_tlb_va_flush_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_tlb_va_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        caller_process_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures isolated(new_u, a, b),
{
    reveal(caller_process_tlb_va_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Recording a caller-unmap flush on a cpu of `a` changes only its running thread and the cpu-set lock mode of its container.
pub proof fn unmap_caller_4k_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same caller-unmap flush record, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_caller_4k_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_flush_step_pre(u1, cpu_id), unmap_caller_4k_record_flush_step(u1, n1, cpu_id),
        unmap_caller_4k_flush_step_pre(u2, cpu_id), unmap_caller_4k_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapCaller4kFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let progress = thread.syscall_progress->Some_0;
        let c = v.containers[thread.owning_ctn];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::UnmapCaller4k { range: progress->UnmapCaller4k_range, unmapped: progress->UnmapCaller4k_unmapped, flushed: true }), ..thread
            }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.without_reader(cpu_id), ..c }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_caller_4k_flushed_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap quota refund on a cpu of `a` raises the quota of a container of `a`, of an ancestor of `a`, or of the running thread
/// of `a`, none of which lies in `b`.
pub proof fn unmap_caller_4k_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after a `unmap_caller_4k_refund` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_refund_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    DomainView {
    containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU { quota_4k: choice->Quotas_0[c].0, ..v.containers[c] }),
    threads: v.threads.insert(v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0, choice->Quotas_1->Some_0), ..v
    }
}

/// The view of `b` after a `unmap_caller_4k_refund` step on a cpu of `b` is `unmap_caller_4k_refund_post_view` of its view before.
pub proof fn unmap_caller_4k_refund_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_caller_4k_refund_step_pre(u, cpu_id), unmap_4k_refund_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_caller_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::UnmapCaller4kRefund, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= unmap_caller_4k_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::UnmapCaller4kRefund, u, n, cpu_id, b))) by { reveal(unmap_caller_4k_refund_post_view); reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same caller-unmap refund step, taken by a cpu of `b` in both states and leaving the same quotas to the
/// containers of `b` and the same running thread, give equal views of `b` afterwards.
pub proof fn unmap_caller_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_refund_step_pre(u1, cpu_id), unmap_4k_refund_step(u1, n1, cpu_id),
        unmap_caller_4k_refund_step_pre(u2, cpu_id), unmap_4k_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapCaller4kRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_caller_4k_refund_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_caller_4k_refund_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_caller_4k_refund_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Exiting a caller unmap on a cpu of `a` unlocks the cpu, its running thread, the caller, and the page table and range windows of the
/// caller's process, which waits for the reply and so lies with its process in the cpu's container, all of `a`.
pub proof fn unmap_caller_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `unmap_caller_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_exit_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let caller = v.threads[caller_ptr];
    let process = v.processes[caller.owning_prc];
    let pt = process.pt->Some_0;
    let windows = pagetable_window_locks_after_unlocking_range(pt.pt_window_locks, thread.syscall_progress->Some_0->UnmapCaller4k_range);
    DomainView {
        processes: v.processes.insert(caller.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: pt.lock_state.without_reader(cpu_id), pt_window_locks: windows, ..pt }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..caller }),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })), ..v
    }
}

/// The view of `b` after a `unmap_caller_4k_exit` step on a cpu of `b` is `unmap_caller_4k_exit_post_view` of its view before.
pub proof fn unmap_caller_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_caller_4k_refund_step_pre(u, cpu_id), unmap_caller_4k_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == unmap_caller_4k_exit_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= unmap_caller_4k_exit_post_view(domain_view(u, b), cpu_id)) by { reveal(unmap_caller_4k_exit_post_view); reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
}

/// Equal views of `b` and the same caller-unmap exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_caller_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_caller_4k_refund_step_pre(u1, cpu_id), unmap_caller_4k_exit_step(u1, n1, cpu_id),
        unmap_caller_4k_refund_step_pre(u2, cpu_id), unmap_caller_4k_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapCaller4kExit, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapCaller4kExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapCaller4kExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_caller_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    unmap_caller_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `unmap_caller_4k_exit_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}
} // verus!
