use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn pci_bar_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    match label {
        StepLabel::MapPciBar4kDirectory | StepLabel::MapPciBar2mDirectory => StepChoice::Directory(new_u.thrd_mp[thrd_ptr].syscall_progress->Some_0, Map::empty()),
        StepLabel::MapPciBar2mL1Reclaim => container_quota_refund_choice(old_u, new_u, cpu_id, b),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn pci_bar_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// The 4K page `page_index` of BAR table slot `slot` is a BAR page of the slot's function.
pub proof fn bar_slot_page_implies_function_of_page(bars: Seq<PciBarEntry>, slot: usize, page_index: usize)
    requires pci_bar_table_wf(bars), slot < bars.len(), bars[slot as int].spec_page_4k(page_index) is Some,
    ensures
        bars[slot as int].spec_page_4k(page_index)->0 % 0x1000 == 0,
        pci_bar_page(bars, bars[slot as int].spec_page_4k(page_index)->0),
        pci_bar_function_of_page(bars, bars[slot as int].spec_page_4k(page_index)->0) == Some(bars[slot as int].bdf),
{
    let e = bars[slot as int];
    let p = e.spec_page_4k(page_index)->0;
    pci_bar_table_wf_at(bars, slot as int);
    assert(PAGE_SZ_4K == 0x1000 && MEM_4K_MASK == 0x0000_ffff_ffff_f000) by (compute);
    assert(p as int == e.base as int / 4096 * 4096 + page_index as int * 4096 && p % 4096 == 0 && e.base as int / 4096 * 4096 <= p) by (nonlinear_arith)
        requires p as int == e.base as int / 4096 * 4096 + page_index as int * 4096, p as int == e.base as int / PAGE_SZ_4K as int * PAGE_SZ_4K as int + page_index as int * PAGE_SZ_4K as int,
            PAGE_SZ_4K == 0x1000, e.base as int / 4096 * 4096 + page_index as int * 4096 < e.base as int + e.size as int, e.base as int + e.size as int <= 0x0001_0000_0000_0000;
    assert(e.covering_4k_pages_contain(p));
    bar_envelope_implies_function_of_page(bars, slot as int, p);
}

/// Every 4K-aligned page inside the 2M chunk `index` of BAR table slot `slot`, the chunk's first page included, is a BAR page of the
/// slot's function.
pub proof fn bar_slot_chunk_page_implies_function_of_page(bars: Seq<PciBarEntry>, slot: usize, index: usize, p: PAddr)
    requires
        pci_bar_table_wf(bars), slot < bars.len(), bars[slot as int].spec_page_2m(index) is Some,
        p % 0x1000 == 0 || p == bars[slot as int].spec_page_2m(index)->0,
        bars[slot as int].spec_page_2m(index)->0 <= p < bars[slot as int].spec_page_2m(index)->0 + 0x200000,
    ensures
        bars[slot as int].spec_page_2m(index)->0 % 0x200000 == 0,
        pci_bar_page(bars, p),
        pci_bar_function_of_page(bars, p) == Some(bars[slot as int].bdf),
{
    let e = bars[slot as int];
    let c = e.spec_page_2m(index)->0;
    pci_bar_table_wf_at(bars, slot as int);
    assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000 && MEM_4K_MASK == 0x0000_ffff_ffff_f000) by (compute);
    assert(c % 0x200000 == 0 && e.base <= c && e.base as int / 4096 * 4096 <= e.base) by (nonlinear_arith)
        requires c as int == (e.base as int + 0x200000 - 1) / 0x200000 * 0x200000 + index as int * 0x200000, c as int + 0x200000 <= e.base as int + e.size as int,
            e.base as int + e.size as int <= 0x0001_0000_0000_0000;
    assert(p % 0x1000 == 0) by (nonlinear_arith) requires p % 0x1000 == 0 || p == c, c % 0x200000 == 0;
    assert(e.covering_4k_pages_contain(p));
    bar_envelope_implies_function_of_page(bars, slot as int, p);
}

/// Entering a 4K BAR map on a cpu of `a` locks only objects of `a`.
pub proof fn map_pci_bar_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, page_index: usize, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_4k_enter_step_pre(old_u, cpu_id, slot, page_index, va),
        map_pci_bar_4k_enter_step(old_u, new_u, cpu_id, va),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 4K BAR map entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn map_pci_bar_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bar_slot: usize, page_index: usize, va: VAddr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_4k_enter_step_pre(u1, cpu_id, bar_slot, page_index, va), map_pci_bar_4k_enter_step(u1, n1, cpu_id, va),
        map_pci_bar_4k_enter_step_pre(u2, cpu_id, bar_slot, page_index, va), map_pci_bar_4k_enter_step(u2, n2, cpu_id, va),
        step_choice(StepLabel::MapPciBar4kEnter { bar_slot, page_index, va }, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar4kEnter { bar_slot, page_index, va }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar4kEnter { bar_slot, page_index, va }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let windows = if pagetable.pt_window_locks.dom().contains(window_of(va)) { pagetable.pt_window_locks.insert(window_of(va), locked) } else { pagetable.pt_window_locks };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: locked, pt_window_locks: windows, ..pagetable }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::MapPciBar4k { va, directory: Map4kDirectory::None }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_4k_enter_step_lr` preserves isolation.
pub proof fn map_pci_bar_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, page_index: usize, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_4k_enter_step_pre(old_u, cpu_id, slot, page_index, va),
        map_pci_bar_4k_enter_step(old_u, new_u, cpu_id, va),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t)
        ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Entering a 2M BAR map on a cpu of `a` locks only objects of `a`.
pub proof fn map_pci_bar_2m_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, index: usize, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_enter_step_pre(old_u, cpu_id, slot, index, va),
        map_pci_bar_2m_enter_step(old_u, new_u, cpu_id, va),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 2M BAR map entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn map_pci_bar_2m_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bar_slot: usize, chunk_index: usize, va: VAddr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_2m_enter_step_pre(u1, cpu_id, bar_slot, chunk_index, va), map_pci_bar_2m_enter_step(u1, n1, cpu_id, va),
        map_pci_bar_2m_enter_step_pre(u2, cpu_id, bar_slot, chunk_index, va), map_pci_bar_2m_enter_step(u2, n2, cpu_id, va),
        step_choice(StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va }, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let windows = if pagetable.pt_window_locks.dom().contains(window_of(va)) { pagetable.pt_window_locks.insert(window_of(va), locked) } else { pagetable.pt_window_locks };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: locked, pt_window_locks: windows, ..pagetable }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::MapPciBar2m { va, directory: Map2mDirectory::None, flushed: false }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_2m_enter_step_lr` preserves isolation.
pub proof fn map_pci_bar_2m_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, index: usize, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_enter_step_pre(old_u, cpu_id, slot, index, va),
        map_pci_bar_2m_enter_step(old_u, new_u, cpu_id, va),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t)
        ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 4K BAR map directory step on a cpu of `a` changes only its running thread and that thread's process.
pub proof fn map_pci_bar_4k_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_4k_directory_step_pre(old_u, cpu_id),
        map_pci_bar_4k_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `map_pci_bar_4k_directory` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn map_pci_bar_4k_directory_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let dir = choice->Directory_0->MapPciBar4k_directory;
    let windows = if dir is L3 { pagetable_window_locks_after_new_l2_page_of(table.pt_window_locks, progress->MapPciBar4k_va, cpu_id) } else { table.pt_window_locks };
    DomainView {
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { pt_window_locks: windows, ..table }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(SyscallProgress::MapPciBar4k { va: progress->MapPciBar4k_va, directory: dir }), ..thread }), ..v
    }
}

/// The view of `b` after a `map_pci_bar_4k_directory` step on a cpu of `b` is `map_pci_bar_4k_directory_post_view` of its view before.
pub proof fn map_pci_bar_4k_directory_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        map_pci_bar_4k_directory_step_pre(u, cpu_id), map_pci_bar_4k_directory_step(u, n, cpu_id),
    ensures domain_view(n, b) == map_pci_bar_4k_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::MapPciBar4kDirectory, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= map_pci_bar_4k_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::MapPciBar4kDirectory, u, n, cpu_id, b))) by { reveal(map_pci_bar_4k_directory_post_view); reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 4K BAR map directory step, taken by a cpu of `b` in both states and recording the same
/// directory level, give equal views of `b` afterwards: the level fixes the window locks.
pub proof fn map_pci_bar_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_4k_directory_step_pre(u1, cpu_id), map_pci_bar_4k_directory_step(u1, n1, cpu_id),
        map_pci_bar_4k_directory_step_pre(u2, cpu_id), map_pci_bar_4k_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::MapPciBar4kDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar4kDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar4kDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    map_pci_bar_4k_directory_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    map_pci_bar_4k_directory_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `map_pci_bar_4k_directory_step_lr` preserves isolation.
pub proof fn map_pci_bar_4k_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_4k_directory_step_pre(old_u, cpu_id),
        map_pci_bar_4k_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 2M BAR map directory step on a cpu of `a` changes only its running thread and that thread's process.
pub proof fn map_pci_bar_2m_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_directory_step_pre(old_u, cpu_id),
        map_pci_bar_2m_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `map_pci_bar_2m_directory` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn map_pci_bar_2m_directory_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let table = process.pt->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let dir = choice->Directory_0->MapPciBar2m_directory;
    let windows = if dir is L3 { pagetable_window_locks_after_new_l2_page_of(table.pt_window_locks, progress->MapPciBar2m_va, cpu_id) } else { table.pt_window_locks };
    DomainView {
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { pt_window_locks: windows, ..table }), ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(SyscallProgress::MapPciBar2m { va: progress->MapPciBar2m_va, directory: dir, flushed: progress->MapPciBar2m_flushed }), ..thread }), ..v
    }
}

/// The view of `b` after a `map_pci_bar_2m_directory` step on a cpu of `b` is `map_pci_bar_2m_directory_post_view` of its view before.
pub proof fn map_pci_bar_2m_directory_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        map_pci_bar_2m_directory_step_pre(u, cpu_id), map_pci_bar_2m_directory_step(u, n, cpu_id),
    ensures domain_view(n, b) == map_pci_bar_2m_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::MapPciBar2mDirectory, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= map_pci_bar_2m_directory_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::MapPciBar2mDirectory, u, n, cpu_id, b))) by { reveal(map_pci_bar_2m_directory_post_view); reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M BAR map directory step, taken by a cpu of `b` in both states and recording the same
/// directory level, give equal views of `b` afterwards: the level fixes the window locks.
pub proof fn map_pci_bar_2m_directory_steps_from_equal_views_and_directory_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_2m_directory_step_pre(u1, cpu_id), map_pci_bar_2m_directory_step(u1, n1, cpu_id),
        map_pci_bar_2m_directory_step_pre(u2, cpu_id), map_pci_bar_2m_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::MapPciBar2mDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    map_pci_bar_2m_directory_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    map_pci_bar_2m_directory_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `map_pci_bar_2m_directory_step_lr` preserves isolation.
pub proof fn map_pci_bar_2m_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_directory_step_pre(old_u, cpu_id),
        map_pci_bar_2m_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A 2M BAR map TLB flush of the hidden empty L1 page on a cpu of `a` read-locks the cpu set of a container of `a` and changes only
/// cpu TLBs, which no domain view contains.
pub proof fn map_pci_bar_2m_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, false),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same TLB flush of the hidden empty L1 page, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn map_pci_bar_2m_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_2m_l1_step_pre(u1, cpu_id, false), current_process_tlb_flush_step(u1, n1, cpu_id),
        map_pci_bar_2m_l1_step_pre(u2, cpu_id, false), current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::MapPciBar2mFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let c = v.containers[thread.owning_ctn];
        DomainView { containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.with_reader(cpu_id), ..c }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_2m_flush_step_lr` preserves isolation.
pub proof fn map_pci_bar_2m_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, false),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the flush of the hidden empty L1 page on a cpu of `a` changes only its running thread and the cpu set lock of its
/// container, a container of `a`.
pub proof fn map_pci_bar_2m_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, false),
        map_pci_bar_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same recording of the empty L1 page's flush, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn map_pci_bar_2m_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_2m_l1_step_pre(u1, cpu_id, false), map_pci_bar_2m_record_flush_step(u1, n1, cpu_id),
        map_pci_bar_2m_l1_step_pre(u2, cpu_id, false), map_pci_bar_2m_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::MapPciBar2mFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let progress = thread.syscall_progress->Some_0;
        let c = v.containers[thread.owning_ctn];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::MapPciBar2m { va: progress->MapPciBar2m_va, directory: progress->MapPciBar2m_directory, flushed: true }), ..thread
            }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.without_reader(cpu_id), ..c }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_2m_flushed_step_lr` preserves isolation.
pub proof fn map_pci_bar_2m_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, false),
        map_pci_bar_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Crediting the reclaimed L1 page's 4K quota on a cpu of `a` changes only the quota of the running thread's container, a container
/// of `a`.
pub proof fn map_pci_bar_2m_l1_reclaim_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, true),
        kernel_u_container_quota_4k_increased(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// Equal views of `b` and the same credit of the reclaimed L1 page, taken by a cpu of `b` in both states and leaving the same quotas to
/// the containers of `b`, give equal views of `b` afterwards.
pub proof fn map_pci_bar_2m_l1_reclaim_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        map_pci_bar_2m_l1_step_pre(u1, cpu_id, true), kernel_u_container_quota_4k_increased(u1, n1, u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
        map_pci_bar_2m_l1_step_pre(u2, cpu_id, true), kernel_u_container_quota_4k_increased(u2, n2, u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
        step_choice(StepLabel::MapPciBar2mL1Reclaim, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mL1Reclaim, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mL1Reclaim, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU { quota_4k: choice->Quotas_0[c].0, ..v.containers[c] }), ..v
    };
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::MapPciBar2mL1Reclaim, u1, n1, cpu_id, b))) by {
        reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::MapPciBar2mL1Reclaim, u2, n2, cpu_id, b))) by {
        reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased);
    };
}

/// The step of `map_pci_bar_2m_l1_reclaim_step_lr` preserves isolation.
pub proof fn map_pci_bar_2m_l1_reclaim_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_l1_step_pre(old_u, cpu_id, true),
        kernel_u_container_quota_4k_increased(old_u, new_u, old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_ctn),
    ensures isolated(new_u, a, b),
{
    reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The exit of a 4K BAR map on a cpu of `a` maps a page of a BAR of a function its process owns into that process of `a` and
/// counts it for the function.
pub proof fn map_pci_bar_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, f: PciBdf, entry: MapEntry, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_4k_exit_step_pre(old_u, cpu_id, va),
        map_pci_bar_4k_exit_step(old_u, new_u, cpu_id, va, f, entry),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same 4K BAR map exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// mapped page and its function come from the BAR table, which the view holds.
pub proof fn map_pci_bar_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bar_slot: usize, page_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar4k_va;
            &&& map_pci_bar_4k_exit_step_pre(u1, cpu_id, va)
            &&& bar_slot < u1.pci_bars.len()
            &&& u1.pci_bars[bar_slot as int].spec_page_4k(page_index) is Some
            &&& map_pci_bar_4k_exit_step(u1, n1, cpu_id, va, u1.pci_bars[bar_slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_4k_page(u1, bar_slot, page_index), thread.owning_ctn))
        }),
        ({
            let thread = u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar4k_va;
            &&& map_pci_bar_4k_exit_step_pre(u2, cpu_id, va)
            &&& bar_slot < u2.pci_bars.len()
            &&& u2.pci_bars[bar_slot as int].spec_page_4k(page_index) is Some
            &&& map_pci_bar_4k_exit_step(u2, n2, cpu_id, va, u2.pci_bars[bar_slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_4k_page(u2, bar_slot, page_index), thread.owning_ctn))
        }),
        step_choice(StepLabel::MapPciBar4kExit { bar_slot, page_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar4kExit { bar_slot, page_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar4kExit { bar_slot, page_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let va = thread.syscall_progress->Some_0->MapPciBar4k_va;
        let f = v.pci_bars[bar_slot as int].bdf;
        let entry = map_pci_bar_io_entry(v.pci_bars[bar_slot as int].spec_page_4k(page_index)->0, thread.owning_ctn);
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                pt: Some(PageTableU {
                    lock_state: LockStateU::Unlocked, mapping_4k: pagetable.mapping_4k.insert(va, entry), pci_functions: pagetable.pci_functions.insert(f, (pagetable.pci_functions[f] + 1) as nat),
                    pt_window_locks: pagetable_window_locks_after_unlocking_range(pagetable.pt_window_locks, spec_va_range_4k(va, 1)), ..pagetable
                }),
                ..process
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_4k_exit_step_lr`, mapping the page `page_index` of BAR table slot `slot`, preserves isolation: the page
/// is a BAR page of a function owned by the mapping process of `a`, so no process of `b` maps it as an IO leaf or covers it with a
/// RAM leaf.
pub proof fn map_pci_bar_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, page_index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ({
            let thread = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar4k_va;
            &&& map_pci_bar_4k_exit_step_pre(old_u, cpu_id, va)
            &&& slot < old_u.pci_bars.len()
            &&& old_u.pci_bars[slot as int].spec_page_4k(page_index) is Some
            &&& map_pci_bar_4k_exit_step(old_u, new_u, cpu_id, va, old_u.pci_bars[slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_4k_page(old_u, slot, page_index), thread.owning_ctn))
        }),
    ensures isolated(new_u, a, b),
{
    let pa = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    assert(old_u.prc_mp.dom().contains(pa) && in_domain(old_u, a, old_u.prc_mp[pa].owning_ctn) && old_u.prc_mp[pa].pt is Some
        && old_u.prc_mp[pa].pt->Some_0.pci_functions.dom().contains(old_u.pci_bars[slot as int].bdf)) by {
        reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    owned_bar_page_implies_outside_domain_leaves(old_u, pa, slot, page_index, b);
    reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// The page `page_index` of BAR table slot `slot`, whose function the page table of process `pa`, outside `b`, holds, is mapped by
/// no 4K, 2M, or 1G page-table leaf or 4K IOMMU leaf of a process of `b`: an IO leaf of such a process maps a BAR page of a function
/// that process owns, and no RAM leaf covers a BAR page.
pub proof fn owned_bar_page_implies_outside_domain_leaves(u: KernelU, pa: RwLockProcessPtr, slot: usize, page_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.prc_mp.dom().contains(pa),
        !in_domain(u, b, u.prc_mp[pa].owning_ctn),
        u.prc_mp[pa].pt is Some,
        slot < u.pci_bars.len(),
        u.pci_bars[slot as int].spec_page_4k(page_index) is Some,
        u.prc_mp[pa].pt->Some_0.pci_functions.dom().contains(u.pci_bars[slot as int].bdf),
    ensures
        ({
            let pg = map_pci_bar_4k_page(u, slot, page_index);
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_4k[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(v) ==> u.prc_mp[q].pt->Some_0.mapping_4k[v].addr != pg
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].it->Some_0.mapping_4k[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].it is Some
                    && u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(v) ==> u.prc_mp[q].it->Some_0.mapping_4k[v].addr != pg
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_2m[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_2m.dom().contains(v) ==> !in_2m_frame(u.prc_mp[q].pt->Some_0.mapping_2m[v].addr, pg)
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_1g[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_1g.dom().contains(v) ==> !in_1g_frame(u.prc_mp[q].pt->Some_0.mapping_1g[v].addr, pg)
        }),
{
    let bars = u.pci_bars;
    let f = bars[slot as int].bdf;
    let pg = map_pci_bar_4k_page(u, slot, page_index);
    reveal(kernel_u_io_leaf_wf); reveal(kernel_u_pci_ownership_wf); reveal(in_2m_frame); reveal(in_1g_frame);
    bar_slot_page_implies_function_of_page(bars, slot, page_index);
    assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(pa));
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_4k[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
            && u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(v) implies u.prc_mp[q].pt->Some_0.mapping_4k[v].addr != pg by {
        let e = u.prc_mp[q].pt->Some_0.mapping_4k[v];
        if e.is_io && e.addr == pg { assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(q)); }
    };
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_2m[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
            && u.prc_mp[q].pt->Some_0.mapping_2m.dom().contains(v) implies !in_2m_frame(u.prc_mp[q].pt->Some_0.mapping_2m[v].addr, pg) by {
        let e = u.prc_mp[q].pt->Some_0.mapping_2m[v];
        if e.is_io && e.addr <= pg < e.addr + 0x200000 {
            bar_chunk_page_implies_function_of_chunk(bars, e.addr, pg);
            assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(q));
        }
    };
}

/// The exit of a 2M BAR map on a cpu of `a` maps a 2M chunk of a BAR of a function its process owns into that process of `a` and
/// counts it for the function.
pub proof fn map_pci_bar_2m_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, f: PciBdf, entry: MapEntry, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        map_pci_bar_2m_exit_step_pre(old_u, cpu_id, va),
        map_pci_bar_2m_exit_step(old_u, new_u, cpu_id, va, f, entry),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// Equal views of `b` and the same 2M BAR map exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// mapped chunk and its function come from the BAR table, which the view holds.
pub proof fn map_pci_bar_2m_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    bar_slot: usize, chunk_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        ({
            let thread = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar2m_va;
            &&& map_pci_bar_2m_exit_step_pre(u1, cpu_id, va)
            &&& bar_slot < u1.pci_bars.len()
            &&& u1.pci_bars[bar_slot as int].spec_page_2m(chunk_index) is Some
            &&& map_pci_bar_2m_exit_step(u1, n1, cpu_id, va, u1.pci_bars[bar_slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_2m_page(u1, bar_slot, chunk_index), thread.owning_ctn))
        }),
        ({
            let thread = u2.thrd_mp[u2.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar2m_va;
            &&& map_pci_bar_2m_exit_step_pre(u2, cpu_id, va)
            &&& bar_slot < u2.pci_bars.len()
            &&& u2.pci_bars[bar_slot as int].spec_page_2m(chunk_index) is Some
            &&& map_pci_bar_2m_exit_step(u2, n2, cpu_id, va, u2.pci_bars[bar_slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_2m_page(u2, bar_slot, chunk_index), thread.owning_ctn))
        }),
        step_choice(StepLabel::MapPciBar2mExit { bar_slot, chunk_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::MapPciBar2mExit { bar_slot, chunk_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::MapPciBar2mExit { bar_slot, chunk_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let va = thread.syscall_progress->Some_0->MapPciBar2m_va;
        let f = v.pci_bars[bar_slot as int].bdf;
        let entry = map_pci_bar_io_entry(v.pci_bars[bar_slot as int].spec_page_2m(chunk_index)->0, thread.owning_ctn);
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU {
                pt: Some(PageTableU {
                    lock_state: LockStateU::Unlocked, mapping_2m: pagetable.mapping_2m.insert(va, entry), pci_functions: pagetable.pci_functions.insert(f, (pagetable.pci_functions[f] + 1) as nat),
                    pt_window_locks: pagetable_window_locks_after_unlocking_range(pagetable.pt_window_locks, spec_va_range_4k(va, 1)), ..pagetable
                }),
                ..process
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `map_pci_bar_2m_exit_step_lr`, mapping the 2M chunk `index` of BAR table slot `slot`, preserves isolation: every
/// page of the chunk is a BAR page of a function owned by the mapping process of `a`, so no process of `b` maps one as an IO leaf or
/// covers one with a RAM leaf.
pub proof fn map_pci_bar_2m_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, slot: usize, index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        ({
            let thread = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0];
            let va = thread.syscall_progress->Some_0->MapPciBar2m_va;
            &&& map_pci_bar_2m_exit_step_pre(old_u, cpu_id, va)
            &&& slot < old_u.pci_bars.len()
            &&& old_u.pci_bars[slot as int].spec_page_2m(index) is Some
            &&& map_pci_bar_2m_exit_step(old_u, new_u, cpu_id, va, old_u.pci_bars[slot as int].bdf, map_pci_bar_io_entry(map_pci_bar_2m_page(old_u, slot, index), thread.owning_ctn))
        }),
    ensures isolated(new_u, a, b),
{
    let pa = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].owning_prc;
    assert(old_u.prc_mp.dom().contains(pa) && in_domain(old_u, a, old_u.prc_mp[pa].owning_ctn) && old_u.prc_mp[pa].pt is Some
        && old_u.prc_mp[pa].pt->Some_0.pci_functions.dom().contains(old_u.pci_bars[slot as int].bdf)) by {
        reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
    owned_bar_chunk_implies_outside_domain_leaves(old_u, pa, slot, index, b);
    reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Every page of the 2M chunk `index` of BAR table slot `slot`, whose function the page table of process `pa`, outside `b`, holds,
/// is mapped by no 4K, 2M, or 1G page-table leaf or 4K IOMMU leaf of a process of `b`.
pub proof fn owned_bar_chunk_implies_outside_domain_leaves(u: KernelU, pa: RwLockProcessPtr, slot: usize, index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.prc_mp.dom().contains(pa),
        !in_domain(u, b, u.prc_mp[pa].owning_ctn),
        u.prc_mp[pa].pt is Some,
        slot < u.pci_bars.len(),
        u.pci_bars[slot as int].spec_page_2m(index) is Some,
        u.prc_mp[pa].pt->Some_0.pci_functions.dom().contains(u.pci_bars[slot as int].bdf),
    ensures
        ({
            let c = map_pci_bar_2m_page(u, slot, index);
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_4k[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(v) ==> !in_2m_frame(c, u.prc_mp[q].pt->Some_0.mapping_4k[v].addr)
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].it->Some_0.mapping_4k[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].it is Some
                    && u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(v) ==> !in_2m_frame(c, u.prc_mp[q].it->Some_0.mapping_4k[v].addr)
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_2m[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_2m.dom().contains(v) ==> u.prc_mp[q].pt->Some_0.mapping_2m[v].addr != c
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_1g[v]]
                u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
                    && u.prc_mp[q].pt->Some_0.mapping_1g.dom().contains(v) ==> !in_1g_frame(u.prc_mp[q].pt->Some_0.mapping_1g[v].addr, c)
        }),
{
    let bars = u.pci_bars;
    let f = bars[slot as int].bdf;
    let c = map_pci_bar_2m_page(u, slot, index);
    reveal(kernel_u_io_leaf_wf); reveal(kernel_u_pci_ownership_wf); reveal(in_2m_frame); reveal(in_1g_frame);
    bar_slot_chunk_page_implies_function_of_page(bars, slot, index, c);
    assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(pa));
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_4k[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
            && u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(v) implies !in_2m_frame(c, u.prc_mp[q].pt->Some_0.mapping_4k[v].addr) by {
        let e = u.prc_mp[q].pt->Some_0.mapping_4k[v];
        if c <= e.addr < c + 0x200000 {
            if e.is_io { bar_page_implies_aligned(bars, e.addr); }
            bar_slot_chunk_page_implies_function_of_page(bars, slot, index, e.addr);
            if e.is_io { assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(q)); }
        }
    };
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].it->Some_0.mapping_4k[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].it is Some
            && u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(v) implies !in_2m_frame(c, u.prc_mp[q].it->Some_0.mapping_4k[v].addr) by {
        let e = u.prc_mp[q].it->Some_0.mapping_4k[v];
        if c <= e.addr < c + 0x200000 { assert(e.addr % 0x1000 == 0); bar_slot_chunk_page_implies_function_of_page(bars, slot, index, e.addr); }
    };
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_2m[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
            && u.prc_mp[q].pt->Some_0.mapping_2m.dom().contains(v) implies u.prc_mp[q].pt->Some_0.mapping_2m[v].addr != c by {
        let e = u.prc_mp[q].pt->Some_0.mapping_2m[v];
        if e.addr == c && e.is_io { assert(u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int] == Some(q)); }
        if e.addr == c && !e.is_io { assert(e.addr <= c < e.addr + 0x200000); }
    };
    assert forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_1g[v]]
        u.prc_mp.dom().contains(q) && in_domain(u, b, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some
            && u.prc_mp[q].pt->Some_0.mapping_1g.dom().contains(v) implies !in_1g_frame(u.prc_mp[q].pt->Some_0.mapping_1g[v].addr, c) by {
        let e = u.prc_mp[q].pt->Some_0.mapping_1g[v];
        if e.addr <= c < e.addr + 0x4000_0000 { assert(!pci_bar_page(bars, c)); }
    };
}

/// Hiding a 4K BAR leaf on a cpu of `a` locks objects of `a` and removes a mapping of a process of `a`.
pub proof fn unmap_pci_bar_4k_hide_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_hide_step_pre(old_u, cpu_id, va),
        unmap_pci_bar_4k_hide_step(old_u, new_u, cpu_id, va),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 4K BAR leaf hiding, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_4k_hide_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    va: VAddr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_4k_hide_step_pre(u1, cpu_id, va), unmap_pci_bar_4k_hide_step(u1, n1, cpu_id, va),
        unmap_pci_bar_4k_hide_step_pre(u2, cpu_id, va), unmap_pci_bar_4k_hide_step(u2, n2, cpu_id, va),
        step_choice(StepLabel::UnmapPciBar4kHide { va }, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar4kHide { va }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar4kHide { va }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: locked, mapping_4k: pagetable.mapping_4k.remove(va), ..pagetable }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::UnmapPciBar4k { va, flushed: false }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_pci_bar_4k_hide_step_lr` preserves isolation: the process's mappings only shrink.
pub proof fn unmap_pci_bar_4k_hide_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_hide_step_pre(old_u, cpu_id, va),
        unmap_pci_bar_4k_hide_step(old_u, new_u, cpu_id, va),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t)
        ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Hiding a 2M BAR leaf on a cpu of `a` locks objects of `a` and removes a mapping of a process of `a`.
pub proof fn unmap_pci_bar_2m_hide_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_hide_step_pre(old_u, cpu_id, va),
        unmap_pci_bar_2m_hide_step(old_u, new_u, cpu_id, va),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 2M BAR leaf hiding, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_2m_hide_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    va: VAddr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_2m_hide_step_pre(u1, cpu_id, va), unmap_pci_bar_2m_hide_step(u1, n1, cpu_id, va),
        unmap_pci_bar_2m_hide_step_pre(u2, cpu_id, va), unmap_pci_bar_2m_hide_step(u2, n2, cpu_id, va),
        step_choice(StepLabel::UnmapPciBar2mHide { va }, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar2mHide { va }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar2mHide { va }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let process = v.processes[thread.owning_prc];
        let pagetable = process.pt->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU { lock_state: locked, mapping_2m: pagetable.mapping_2m.remove(va), ..pagetable }), ..process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::UnmapPciBar2m { va, flushed: false }), ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_pci_bar_2m_hide_step_lr` preserves isolation: the process's mappings only shrink.
pub proof fn unmap_pci_bar_2m_hide_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_hide_step_pre(old_u, cpu_id, va),
        unmap_pci_bar_2m_hide_step(old_u, new_u, cpu_id, va),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] old_u.thrd_mp.dom().contains(t)
        ==> new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// A BAR unmap TLB flush on a cpu of `a` read-locks the cpu set of a container of `a` and changes only cpu TLBs, which no domain
/// view contains.
pub proof fn unmap_pci_bar_4k_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_flush_step_pre(old_u, cpu_id) || unmap_pci_bar_2m_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 4K BAR unmap TLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_4k_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_4k_flush_step_pre(u1, cpu_id), current_process_tlb_flush_step(u1, n1, cpu_id),
        unmap_pci_bar_4k_flush_step_pre(u2, cpu_id), current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapPciBar4kFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar4kFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar4kFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let c = v.containers[thread.owning_ctn];
        DomainView { containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.with_reader(cpu_id), ..c }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M BAR unmap TLB flush, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_2m_flush_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_2m_flush_step_pre(u1, cpu_id), current_process_tlb_flush_step(u1, n1, cpu_id),
        unmap_pci_bar_2m_flush_step_pre(u2, cpu_id), current_process_tlb_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapPciBar2mFlush, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar2mFlush, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar2mFlush, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let c = v.containers[thread.owning_ctn];
        DomainView { containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.with_reader(cpu_id), ..c }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_pci_bar_4k_flush_step_lr` preserves isolation.
pub proof fn unmap_pci_bar_4k_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_flush_step_pre(old_u, cpu_id) || unmap_pci_bar_2m_flush_step_pre(old_u, cpu_id),
        current_process_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the 4K BAR unmap flush on a cpu of `a` changes only its running thread and the cpu set lock of its container.
pub proof fn unmap_pci_bar_4k_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_flush_step_pre(old_u, cpu_id),
        unmap_pci_bar_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same recording of the 4K BAR unmap flush, taken by a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn unmap_pci_bar_4k_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_4k_flush_step_pre(u1, cpu_id), unmap_pci_bar_4k_record_flush_step(u1, n1, cpu_id),
        unmap_pci_bar_4k_flush_step_pre(u2, cpu_id), unmap_pci_bar_4k_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapPciBar4kFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar4kFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar4kFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let c = v.containers[thread.owning_ctn];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::UnmapPciBar4k { va: thread.syscall_progress->Some_0->UnmapPciBar4k_va, flushed: true }), ..thread }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.without_reader(cpu_id), ..c }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_pci_bar_4k_flushed_step_lr` preserves isolation.
pub proof fn unmap_pci_bar_4k_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_flush_step_pre(old_u, cpu_id),
        unmap_pci_bar_4k_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the 2M BAR unmap flush on a cpu of `a` changes only its running thread and the cpu set lock of its container.
pub proof fn unmap_pci_bar_2m_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_flush_step_pre(old_u, cpu_id),
        unmap_pci_bar_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same recording of the 2M BAR unmap flush, taken by a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn unmap_pci_bar_2m_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_2m_flush_step_pre(u1, cpu_id), unmap_pci_bar_2m_record_flush_step(u1, n1, cpu_id),
        unmap_pci_bar_2m_flush_step_pre(u2, cpu_id), unmap_pci_bar_2m_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::UnmapPciBar2mFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar2mFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar2mFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let c = v.containers[thread.owning_ctn];
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::UnmapPciBar2m { va: thread.syscall_progress->Some_0->UnmapPciBar2m_va, flushed: true }), ..thread }),
            containers: v.containers.insert(thread.owning_ctn, ContainerU { cpu_set_lock: c.cpu_set_lock.without_reader(cpu_id), ..c }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `unmap_pci_bar_2m_flushed_step_lr` preserves isolation.
pub proof fn unmap_pci_bar_2m_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_flush_step_pre(old_u, cpu_id),
        unmap_pci_bar_2m_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The exit of a 4K BAR unmap on a cpu of `a` lowers a mapping count of its process, a process of `a`, and unlocks objects of `a`.
pub proof fn unmap_pci_bar_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, f: PciBdf, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_exit_step_pre(old_u, cpu_id),
        unmap_pci_bar_4k_exit_step(old_u, new_u, cpu_id, f),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after an `unmap_pci_bar_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_pci_bar_4k_exit_post_view(v: DomainView, cpu_id: CpuId, pci_function: PciBdf) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let pagetable = process.pt->Some_0;
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            pt: Some(PageTableU { lock_state: LockStateU::Unlocked, pci_functions: pagetable.pci_functions.insert(pci_function, (pagetable.pci_functions[pci_function] - 1) as nat), ..pagetable }), ..process
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
    }
}

/// The view of `b` after an `unmap_pci_bar_4k_exit` step on a cpu of `b` is `unmap_pci_bar_4k_exit_post_view` of its view before.
pub proof fn unmap_pci_bar_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, pci_function: PciBdf,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_pci_bar_4k_exit_step_pre(u, cpu_id), unmap_pci_bar_4k_exit_step(u, n, cpu_id, pci_function),
    ensures domain_view(n, b) == unmap_pci_bar_4k_exit_post_view(domain_view(u, b), cpu_id, pci_function),
{
    assert(domain_view(n, b) =~~= unmap_pci_bar_4k_exit_post_view(domain_view(u, b), cpu_id, pci_function)) by {
        reveal(unmap_pci_bar_4k_exit_post_view); reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same 4K BAR unmap exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    pci_function: PciBdf, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_4k_exit_step_pre(u1, cpu_id), unmap_pci_bar_4k_exit_step(u1, n1, cpu_id, pci_function),
        unmap_pci_bar_4k_exit_step_pre(u2, cpu_id), unmap_pci_bar_4k_exit_step(u2, n2, cpu_id, pci_function),
        step_choice(StepLabel::UnmapPciBar4kExit { pci_function }, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar4kExit { pci_function }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar4kExit { pci_function }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_pci_bar_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, pci_function, b);
    unmap_pci_bar_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, pci_function, b);
}

/// The step of `unmap_pci_bar_4k_exit_step_lr` preserves isolation.
pub proof fn unmap_pci_bar_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, f: PciBdf, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_4k_exit_step_pre(old_u, cpu_id),
        unmap_pci_bar_4k_exit_step(old_u, new_u, cpu_id, f),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The exit of a 2M BAR unmap on a cpu of `a` lowers a mapping count of its process, a process of `a`, and unlocks objects of `a`.
pub proof fn unmap_pci_bar_2m_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, f: PciBdf, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_exit_step_pre(old_u, cpu_id),
        unmap_pci_bar_2m_exit_step(old_u, new_u, cpu_id, f),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after an `unmap_pci_bar_2m_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn unmap_pci_bar_2m_exit_post_view(v: DomainView, cpu_id: CpuId, pci_function: PciBdf) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let process = v.processes[thread.owning_prc];
    let pagetable = process.pt->Some_0;
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })),
        processes: v.processes.insert(thread.owning_prc, ProcessU {
            pt: Some(PageTableU { lock_state: LockStateU::Unlocked, pci_functions: pagetable.pci_functions.insert(pci_function, (pagetable.pci_functions[pci_function] - 1) as nat), ..pagetable }), ..process
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }), ..v
    }
}

/// The view of `b` after an `unmap_pci_bar_2m_exit` step on a cpu of `b` is `unmap_pci_bar_2m_exit_post_view` of its view before.
pub proof fn unmap_pci_bar_2m_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, pci_function: PciBdf,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        unmap_pci_bar_2m_exit_step_pre(u, cpu_id), unmap_pci_bar_2m_exit_step(u, n, cpu_id, pci_function),
    ensures domain_view(n, b) == unmap_pci_bar_2m_exit_post_view(domain_view(u, b), cpu_id, pci_function),
{
    assert(domain_view(n, b) =~~= unmap_pci_bar_2m_exit_post_view(domain_view(u, b), cpu_id, pci_function)) by {
        reveal(unmap_pci_bar_2m_exit_post_view); reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same 2M BAR unmap exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn unmap_pci_bar_2m_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    pci_function: PciBdf, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        unmap_pci_bar_2m_exit_step_pre(u1, cpu_id), unmap_pci_bar_2m_exit_step(u1, n1, cpu_id, pci_function),
        unmap_pci_bar_2m_exit_step_pre(u2, cpu_id), unmap_pci_bar_2m_exit_step(u2, n2, cpu_id, pci_function),
        step_choice(StepLabel::UnmapPciBar2mExit { pci_function }, u1, n1, cpu_id, b) == step_choice(StepLabel::UnmapPciBar2mExit { pci_function }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::UnmapPciBar2mExit { pci_function }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    unmap_pci_bar_2m_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, pci_function, b);
    unmap_pci_bar_2m_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, pci_function, b);
}

/// The step of `unmap_pci_bar_2m_exit_step_lr` preserves isolation.
pub proof fn unmap_pci_bar_2m_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, f: PciBdf, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_pci_bar_2m_exit_step_pre(old_u, cpu_id),
        unmap_pci_bar_2m_exit_step(old_u, new_u, cpu_id, f),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K and 2M BAR map and unmap results of a running cpu of `b` read only the view of `b`, which includes the BAR table.
pub proof fn pci_bar_syscall_results_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, slot: usize, index: usize, va: VAddr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures
        map_pci_bar_4k_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_4k_syscall_result(u2, cpu_id, slot, index, va),
        map_pci_bar_2m_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_2m_syscall_result(u2, cpu_id, slot, index, va),
        unmap_pci_bar_4k_syscall_result(u1, cpu_id, va) == unmap_pci_bar_4k_syscall_result(u2, cpu_id, va),
        unmap_pci_bar_2m_syscall_result(u1, cpu_id, va) == unmap_pci_bar_2m_syscall_result(u2, cpu_id, va),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        let thread = u1.thrd_mp[cpu.current_thrd->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        &&& v1.processes.dom().contains(thread.owning_prc) && v1.processes[thread.owning_prc] == v2.processes[thread.owning_prc]
        &&& v1.pci_bars == v2.pci_bars
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
