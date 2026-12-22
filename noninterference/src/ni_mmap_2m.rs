use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn mmap_2m_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let thread = old_u.thrd_mp[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    match label {
        StepLabel::Mmap2mL1Reclaim => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        StepLabel::Mmap2mLeaf => StepChoice::Entry(new_u.prc_mp[thread.owning_prc].pt->Some_0.mapping_2m[progress->Mmap2m_range.view()[progress->Mmap2m_mapped as int]]),
        StepLabel::Map2mDirectory => StepChoice::Directory(new_u.thrd_mp[thrd_ptr].syscall_progress->Some_0, new_u.prc_mp[thread.owning_prc].pt->Some_0.pt_window_locks),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn mmap_2m_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering 2M mmap on a cpu of `a` locks only objects of `a`.
pub proof fn mmap_2m_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_enter_step_pre(old_u, cpu_id, range, phase),
        mmap_2m_enter_step(old_u, new_u, cpu_id, range, phase),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `mmap_2m_enter` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn mmap_2m_enter_post_view(v: DomainView, cpu_id: CpuId, range_2m: VaRange2m, phase_2m: Map2mPhase) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    let progress = SyscallProgress::Mmap2m { range: range_2m, mapped: 0, directory: Map2mDirectory::None, phase: phase_2m, flushed: false };
    let table_lock = if phase_2m is Read { table.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            pt: Some(PageTableU { lock_state: table_lock, pt_window_locks: pagetable_window_locks_after_locking_range(table.pt_window_locks, range_2m.covering_4k_range(), cpu_id), ..table }), ..process
        }), ..v
    }
}

/// The view of `b` after a `mmap_2m_enter` step on a cpu of `b` is `mmap_2m_enter_post_view` of its view before.
pub proof fn mmap_2m_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, range_2m: VaRange2m,
    phase_2m: Map2mPhase, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        mmap_2m_enter_step_pre(u, cpu_id, range_2m, phase_2m), mmap_2m_enter_step(u, n, cpu_id, range_2m, phase_2m),
    ensures domain_view(n, b) == mmap_2m_enter_post_view(domain_view(u, b), cpu_id, range_2m, phase_2m),
{
    assert(domain_view(n, b) =~~= mmap_2m_enter_post_view(domain_view(u, b), cpu_id, range_2m, phase_2m)) by {
        reveal(mmap_2m_enter_post_view); reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same 2M mmap entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn mmap_2m_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, range_2m: VaRange2m, phase_2m: Map2mPhase, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_enter_step_pre(u1, cpu_id, range_2m, phase_2m), mmap_2m_enter_step(u1, n1, cpu_id, range_2m, phase_2m),
        mmap_2m_enter_step_pre(u2, cpu_id, range_2m, phase_2m), mmap_2m_enter_step(u2, n2, cpu_id, range_2m, phase_2m),
        step_choice(StepLabel::Mmap2mEnter { range_2m, phase_2m }, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mEnter { range_2m, phase_2m }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mEnter { range_2m, phase_2m }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    mmap_2m_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, range_2m, phase_2m, b);
    mmap_2m_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, range_2m, phase_2m, b);
}

/// The step of `mmap_2m_enter_step_lr` preserves isolation.
pub proof fn mmap_2m_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_enter_step_pre(old_u, cpu_id, range, phase),
        mmap_2m_enter_step(old_u, new_u, cpu_id, range, phase),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Holding the cpu and thread for a 2M mmap on a cpu of `a` locks only objects of `a`.
pub proof fn mmap_2m_hold_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange2m, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_hold_step_pre(old_u, cpu_id, range),
        mmap_hold_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same 2M mmap hold step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn mmap_2m_hold_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, range_2m: VaRange2m, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_hold_step_pre(u1, cpu_id, range_2m), mmap_hold_step(u1, n1, cpu_id),
        mmap_2m_hold_step_pre(u2, cpu_id, range_2m), mmap_hold_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mHold { range_2m }, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mHold { range_2m }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mHold { range_2m }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[thrd_ptr] }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `mmap_2m_hold_step_lr` preserves isolation.
pub proof fn mmap_2m_hold_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange2m, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_hold_step_pre(old_u, cpu_id, range),
        mmap_hold_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Releasing the cpu and thread of a rejected 2M mmap on a cpu of `a` unlocks only objects of `a`.
pub proof fn mmap_2m_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_release_step_pre(old_u, cpu_id),
        mmap_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_release_step_pre); reveal(mmap_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same 2M mmap release step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn mmap_2m_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_release_step_pre(u1, cpu_id), mmap_release_step(u1, n1, cpu_id),
        mmap_release_step_pre(u2, cpu_id), mmap_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..v.threads[thrd_ptr] }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(mmap_release_step_pre); reveal(mmap_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(mmap_release_step_pre); reveal(mmap_release_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `mmap_2m_release_step_lr` preserves isolation.
pub proof fn mmap_2m_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_release_step_pre(old_u, cpu_id),
        mmap_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_release_step_pre); reveal(mmap_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 2M mmap directory step on a cpu of `a` changes only its running thread and that thread's process.
pub proof fn mmap_2m_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_directory_step_pre(old_u, cpu_id),
        mmap_2m_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `mmap_2m_directory` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn mmap_2m_directory_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    DomainView {
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { pt_window_locks: choice->Directory_1, ..table }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(choice->Directory_0), ..thread }), ..v
    }
}

/// The view of `b` after a `mmap_2m_directory` step on a cpu of `b` is `mmap_2m_directory_post_view` of its view before.
pub proof fn mmap_2m_directory_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        mmap_2m_directory_step_pre(u, cpu_id), mmap_2m_directory_step(u, n, cpu_id),
    ensures domain_view(n, b) == mmap_2m_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Map2mDirectory, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= mmap_2m_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Map2mDirectory, u, n, cpu_id, b))) by { reveal(mmap_2m_directory_post_view); reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M mmap directory step, taken by a cpu of `b` in both states and installing the same
/// directory level and window locks, give equal views of `b` afterwards.
pub proof fn mmap_2m_directory_steps_from_equal_views_and_directory_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_directory_step_pre(u1, cpu_id), mmap_2m_directory_step(u1, n1, cpu_id),
        mmap_2m_directory_step_pre(u2, cpu_id), mmap_2m_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::Map2mDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::Map2mDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Map2mDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    mmap_2m_directory_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    mmap_2m_directory_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `mmap_2m_directory_step_lr` preserves isolation.
pub proof fn mmap_2m_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_directory_step_pre(old_u, cpu_id),
        mmap_2m_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Downgrading the pagetable lock of a 2M mmap on a cpu of `a` changes only its running thread and that thread's process.
pub proof fn mmap_2m_downgrade_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_downgrade_step_pre(old_u, cpu_id),
        mmap_2m_downgrade_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `mmap_2m_downgrade` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn mmap_2m_downgrade_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let filled = SyscallProgress::Mmap2m { range: progress->Mmap2m_range, mapped: progress->Mmap2m_mapped, directory: Map2mDirectory::None, phase: Map2mPhase::Filled, flushed: progress->Mmap2m_flushed };
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(filled), ..thread }),
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: table.lock_state.with_reader(cpu_id), ..table }), ..process }), ..v
    }
}

/// The view of `b` after a `mmap_2m_downgrade` step on a cpu of `b` is `mmap_2m_downgrade_post_view` of its view before.
pub proof fn mmap_2m_downgrade_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        mmap_2m_downgrade_step_pre(u, cpu_id), mmap_2m_downgrade_step(u, n, cpu_id),
    ensures domain_view(n, b) == mmap_2m_downgrade_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= mmap_2m_downgrade_post_view(domain_view(u, b), cpu_id)) by { reveal(mmap_2m_downgrade_post_view); reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M mmap downgrade step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn mmap_2m_downgrade_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_downgrade_step_pre(u1, cpu_id), mmap_2m_downgrade_step(u1, n1, cpu_id),
        mmap_2m_downgrade_step_pre(u2, cpu_id), mmap_2m_downgrade_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mDowngrade, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mDowngrade, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mDowngrade, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    mmap_2m_downgrade_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    mmap_2m_downgrade_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `mmap_2m_downgrade_step_lr` preserves isolation.
pub proof fn mmap_2m_downgrade_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_downgrade_step_pre(old_u, cpu_id),
        mmap_2m_downgrade_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 2M mmap TLB flush on a cpu of `a` read-locks the cpu set of a container of `a` and changes only cpu TLBs, which no
/// domain view contains.
pub proof fn mmap_2m_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `mmap_2m_flush` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn mmap_2m_flush_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let thread = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0];
    let container = v.containers[thread.owning_ctn];
    DomainView { containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }), ..v }
}

/// The view of `b` after a `mmap_2m_flush` step on a cpu of `b` is `mmap_2m_flush_post_view` of its view before.
pub proof fn mmap_2m_flush_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        mmap_2m_flush_step_pre(u, cpu_id), current_process_tlb_flush_step(u, n, cpu_id),
    ensures domain_view(n, b) == mmap_2m_flush_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= mmap_2m_flush_post_view(domain_view(u, b), cpu_id)) by { reveal(mmap_2m_flush_post_view); reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M mmap flush step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn mmap_2m_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_flush_step_pre(u1, cpu_id), current_process_tlb_flush_step(u1, n1, cpu_id),
        mmap_2m_flush_step_pre(u2, cpu_id), current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    mmap_2m_flush_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    mmap_2m_flush_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `mmap_2m_flush_step_lr` preserves isolation.
pub proof fn mmap_2m_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the 2M mmap flush on a cpu of `a` changes only its running thread's progress and the cpu-set readers of its container.
pub proof fn mmap_2m_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_flush_step_pre(old_u, cpu_id),
        mmap_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 2M mmap flushed step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn mmap_2m_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_flush_step_pre(u1, cpu_id), mmap_2m_record_flush_step(u1, n1, cpu_id),
        mmap_2m_flush_step_pre(u2, cpu_id), mmap_2m_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let container = v.containers[thread.owning_ctn];
        let progress = thread.syscall_progress->Some_0;
        let flushed = SyscallProgress::Mmap2m { range: progress->Mmap2m_range, mapped: progress->Mmap2m_mapped, directory: progress->Mmap2m_directory, phase: progress->Mmap2m_phase, flushed: true };
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(flushed), ..thread }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `mmap_2m_flushed_step_lr` preserves isolation.
pub proof fn mmap_2m_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_flush_step_pre(old_u, cpu_id),
        mmap_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Reclaiming a hidden L1 table of a 2M mmap on a cpu of `a` raises the 4K quota of a container of `a` or of an ancestor
/// of `a`, neither of which lies in `b`.
pub proof fn mmap_2m_l1_reclaim_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_reclaim_step_pre(old_u, cpu_id),
        kernel_u_container_quota_4k_increased(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// Equal views of `b` and the same 2M mmap L1 reclaim, taken by a cpu of `b` in both states and leaving the same quotas in `b`,
/// give equal views of `b` afterwards.
pub proof fn mmap_2m_l1_reclaim_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_reclaim_step_pre(u1, cpu_id), kernel_u_container_quota_4k_increased(u1, n1, u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
        mmap_2m_reclaim_step_pre(u2, cpu_id), kernel_u_container_quota_4k_increased(u2, n2, u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
        step_choice(StepLabel::Mmap2mL1Reclaim, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mL1Reclaim, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mL1Reclaim, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU { quota_4k: choice->Quotas_0[c].0, ..v.containers[c] }), ..v
    };
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::Mmap2mL1Reclaim, u1, n1, cpu_id, b))) by {
        reveal(kernel_u_container_quota_4k_increased);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::Mmap2mL1Reclaim, u2, n2, cpu_id, b))) by {
        reveal(kernel_u_container_quota_4k_increased);
    };
}

/// The step of `mmap_2m_l1_reclaim_step_lr` preserves isolation.
pub proof fn mmap_2m_l1_reclaim_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_reclaim_step_pre(old_u, cpu_id),
        kernel_u_container_quota_4k_increased(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 2M mmap leaf on a cpu of `a` maps a 2M frame that no mapping reaches, into a process of `a`.
pub proof fn mmap_2m_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_leaf_step_pre(old_u, cpu_id),
        mmap_2m_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `mmap_2m_leaf` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn mmap_2m_leaf_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let pagetable = process.pt->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap2m_range.view()[progress->Mmap2m_mapped as int];
    DomainView {
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { mapping_2m: pagetable.mapping_2m.insert(va, choice->Entry_0), ..pagetable }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { quota_2m: (thread.quota_2m - 1) as usize, syscall_progress: mmap_2m_progress_after_leaf(thread.syscall_progress), ..thread }), ..v
    }
}

/// The view of `b` after a `mmap_2m_leaf` step on a cpu of `b` is `mmap_2m_leaf_post_view` of its view before.
pub proof fn mmap_2m_leaf_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        mmap_2m_leaf_step_pre(u, cpu_id), mmap_2m_leaf_step(u, n, cpu_id),
    ensures domain_view(n, b) == mmap_2m_leaf_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Mmap2mLeaf, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= mmap_2m_leaf_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::Mmap2mLeaf, u, n, cpu_id, b))) by { reveal(mmap_2m_leaf_post_view); reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M mmap leaf step, taken by a cpu of `b` in both states and installing the same entry, give
/// equal views of `b` afterwards.
pub proof fn mmap_2m_leaf_steps_from_equal_views_and_entry_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_leaf_step_pre(u1, cpu_id), mmap_2m_leaf_step(u1, n1, cpu_id),
        mmap_2m_leaf_step_pre(u2, cpu_id), mmap_2m_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    mmap_2m_leaf_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    mmap_2m_leaf_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `mmap_2m_leaf_step_lr` preserves isolation.
pub proof fn mmap_2m_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_leaf_step_pre(old_u, cpu_id),
        mmap_2m_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr[cpu_id as int].current_thrd->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let entry = new_u.prc_mp.spec_index(thread.owning_prc).pt->Some_0.mapping_2m.spec_index(progress->Mmap2m_range.view()[progress->Mmap2m_mapped as int]);
    reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    assert(forall|p: RwLockProcessPtr, v: VAddr| #![trigger old_u.prc_mp[p].pt->Some_0.mapping_4k[v]]
        old_u.prc_mp.dom().contains(p) && old_u.prc_mp[p].pt is Some && old_u.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(v)
            ==> !in_2m_frame(entry.addr, old_u.prc_mp[p].pt->Some_0.mapping_4k[v].addr)) by { reveal(in_2m_frame); };
    assert(forall|p: RwLockProcessPtr, v: VAddr| #![trigger old_u.prc_mp[p].it->Some_0.mapping_4k[v]]
        old_u.prc_mp.dom().contains(p) && old_u.prc_mp[p].it is Some && old_u.prc_mp[p].it->Some_0.mapping_4k.dom().contains(v)
            ==> !in_2m_frame(entry.addr, old_u.prc_mp[p].it->Some_0.mapping_4k[v].addr)) by { reveal(in_2m_frame); };
    assert(forall|p: RwLockProcessPtr, v: VAddr| #![trigger old_u.prc_mp[p].pt->Some_0.mapping_1g[v]]
        old_u.prc_mp.dom().contains(p) && old_u.prc_mp[p].pt is Some && old_u.prc_mp[p].pt->Some_0.mapping_1g.dom().contains(v)
            ==> !in_1g_frame(old_u.prc_mp[p].pt->Some_0.mapping_1g[v].addr, entry.addr)) by { reveal(in_1g_frame); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Exiting 2M mmap on a cpu of `a` unlocks only objects of `a`.
pub proof fn mmap_2m_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_exit_step_pre(old_u, cpu_id),
        mmap_2m_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same 2M mmap exit step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn mmap_2m_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        mmap_2m_exit_step_pre(u1, cpu_id), mmap_2m_exit_step(u1, n1, cpu_id),
        mmap_2m_exit_step_pre(u2, cpu_id), mmap_2m_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::Mmap2mExit, u1, n1, cpu_id, b) == step_choice(StepLabel::Mmap2mExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Mmap2mExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let table = process.pt->Some_0;
        let windows = pagetable_window_locks_after_unlocking_range(table.pt_window_locks, thread.syscall_progress->Some_0->Mmap2m_range.covering_4k_range());
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                pt: Some(PageTableU { lock_state: table.lock_state.without_reader(cpu_id), pt_window_locks: windows, ..table }), ..process
            }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `mmap_2m_exit_step_lr` preserves isolation.
pub proof fn mmap_2m_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        mmap_2m_exit_step_pre(old_u, cpu_id),
        mmap_2m_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 2M mmap result of a running cpu of `b` reads only the view of `b`.
pub proof fn mmap_2m_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures mmap_2m_syscall_result(u1, cpu_id, va, range) == mmap_2m_syscall_result(u2, cpu_id, va, range),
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
