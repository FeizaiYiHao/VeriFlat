use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn mmap_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    match label {
        StepLabel::Mmap4kLeaf => StepChoice::Entry(new_u.process_map[thread.owning_proc].pagetable->Some_0.mapping_4k[progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int]]),
        StepLabel::Mmap4kDirectory => StepChoice::Directory(new_u.thread_map[thrd_ptr].syscall_progress->Some_0, new_u.process_map[thread.owning_proc].pagetable->Some_0.pagetable_window_locks),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn mmap_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering mmap on a cpu of `a` locks only objects of `a`.
pub proof fn mmap_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, phase: Mmap4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_enter_step_pre(old_u, cpu_id, range, phase),
        mmap_4k_enter_step(old_u, new_u, cpu_id, range, phase),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `mmap_4k_enter_step_lr` preserves isolation.
pub proof fn mmap_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, phase: Mmap4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_enter_step_pre(old_u, cpu_id, range, phase),
        mmap_4k_enter_step(old_u, new_u, cpu_id, range, phase),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step);
    assert(new_u.thread_map.dom() =~= old_u.thread_map.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] old_u.thread_map.dom().contains(t)
        ==> new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container && new_u.thread_map[t].state == old_u.thread_map[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Holding the cpu and thread on a cpu of `a` locks only objects of `a`.
pub proof fn mmap_4k_hold_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_hold_step_pre(old_u, cpu_id, range),
        mmap_4k_hold_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_hold_step_pre); reveal(mmap_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `mmap_4k_hold_step_lr` preserves isolation.
pub proof fn mmap_4k_hold_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_hold_step_pre(old_u, cpu_id, range),
        mmap_4k_hold_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_hold_step_pre); reveal(mmap_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Releasing the cpu and thread on a cpu of `a` unlocks only objects of `a`.
pub proof fn mmap_4k_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_release_step_pre(old_u, cpu_id),
        mmap_4k_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_release_step_pre); reveal(mmap_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `mmap_4k_release_step_lr` preserves isolation.
pub proof fn mmap_4k_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_release_step_pre(old_u, cpu_id),
        mmap_4k_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_release_step_pre); reveal(mmap_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An mmap directory step on a cpu of `a` changes only its running thread.
pub proof fn mmap_4k_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_directory_step_pre(old_u, cpu_id),
        mmap_4k_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same mmap directory step, taken by a cpu of `b` in both states and installing the same directory
/// level and window locks, give equal views of `b` afterwards.
pub proof fn mmap_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_4k_directory_step_pre(u1, cpu_id), mmap_4k_directory_step(u1, n1, cpu_id),
        mmap_4k_directory_step_pre(u2, cpu_id), mmap_4k_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap4kDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap4kDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap4kDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_proc];
        let table = process.pagetable->Some_0;
        DomainView {
            processes: v.processes.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { pagetable_window_locks: choice->Directory_1, ..table }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(choice->Directory_0), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::Mmap4kDirectory, u1, n1, cpu_id, b))) by {
        reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::Mmap4kDirectory, u2, n2, cpu_id, b))) by {
        reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
}

/// The step of `mmap_4k_directory_step_lr` preserves isolation.
pub proof fn mmap_4k_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_directory_step_pre(old_u, cpu_id),
        mmap_4k_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Downgrading the pagetable lock on a cpu of `a` changes only its running thread and that thread's process.
pub proof fn mmap_4k_downgrade_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_downgrade_step_pre(old_u, cpu_id),
        mmap_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `mmap_4k_downgrade_step_lr` preserves isolation.
pub proof fn mmap_4k_downgrade_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_downgrade_step_pre(old_u, cpu_id),
        mmap_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An mmap leaf on a cpu of `a` maps a page that no process maps, into a process of `a`.
pub proof fn mmap_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_leaf_step_pre(old_u, cpu_id),
        mmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same mmap leaf step, taken by a cpu of `b` in both states and installing the same entry, give
/// equal views of `b` afterwards.
pub proof fn mmap_4k_leaf_steps_from_equal_views_and_entry_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_4k_leaf_step_pre(u1, cpu_id), mmap_4k_leaf_step(u1, n1, cpu_id),
        mmap_4k_leaf_step_pre(u2, cpu_id), mmap_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_proc];
        let pagetable = process.pagetable->Some_0;
        let progress = thread.syscall_progress->Some_0;
        let va = progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int];
        DomainView {
            processes: v.processes.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { mapping_4k: pagetable.mapping_4k.insert(va, choice->Entry_0), ..pagetable }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: mmap_4k_progress_after_leaf(thread.syscall_progress), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::Mmap4kLeaf, u1, n1, cpu_id, b))) by {
        reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::Mmap4kLeaf, u2, n2, cpu_id, b))) by {
        reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
}

/// The step of `mmap_4k_leaf_step_lr` preserves isolation.
pub proof fn mmap_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_leaf_step_pre(old_u, cpu_id),
        mmap_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let thread = old_u.thread_map.spec_index(old_u.cpu_array[cpu_id as int].current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let entry = new_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_4k.spec_index(progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int]);
    reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    assert(forall|p: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[p].pagetable->Some_0.mapping_2m[v]]
        old_u.process_map.dom().contains(p) && old_u.process_map[p].pagetable is Some && old_u.process_map[p].pagetable->Some_0.mapping_2m.dom().contains(v)
            ==> !in_2m_frame(old_u.process_map[p].pagetable->Some_0.mapping_2m[v].addr, entry.addr)) by { reveal(in_2m_frame); };
    assert(forall|p: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[p].pagetable->Some_0.mapping_1g[v]]
        old_u.process_map.dom().contains(p) && old_u.process_map[p].pagetable is Some && old_u.process_map[p].pagetable->Some_0.mapping_1g.dom().contains(v)
            ==> !in_1g_frame(old_u.process_map[p].pagetable->Some_0.mapping_1g[v].addr, entry.addr)) by { reveal(in_1g_frame); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Exiting mmap on a cpu of `a` unlocks only objects of `a`.
pub proof fn mmap_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_exit_step_pre(old_u, cpu_id),
        mmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `mmap_4k_exit_step_lr` preserves isolation.
pub proof fn mmap_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_4k_exit_step_pre(old_u, cpu_id),
        mmap_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K mmap result of a running cpu of `b` reads only the view of `b`.
pub proof fn mmap_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures mmap_4k_syscall_result(u1, cpu_id, va, range) == mmap_4k_syscall_result(u2, cpu_id, va, range),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thread = u1.thread_map[cpu.current_thread->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thread->Some_0) && v1.threads[cpu.current_thread->Some_0] == v2.threads[cpu.current_thread->Some_0]
        &&& v1.processes.dom().contains(thread.owning_proc) && v1.processes[thread.owning_proc] == v2.processes[thread.owning_proc]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
