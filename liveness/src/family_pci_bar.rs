//! The four PCI BAR calls: BAR map at 4K and 2M and BAR unmap at 4K and 2M.
//! Each write-holds its cpu, its running thread, and the page table of the thread's process from its enter or hide step to
//! its exit step (`table_writing`). The two map calls also write-hold the 2M window of `va` when it exists, and a directory
//! step that adds an L2 page adds that window write-held (`table_range` is the one page at `va`); the two unmap calls hold no
//! window. Every step past the first needs only the call's own locks, so the map exit, or the unmap flush and exit, is always
//! enabled, and a call records at most the step count its trace specification states (`bounds`).
//!
//! The enter steps of the two map calls need `spec_va_range_4k(va, 1).wf()`, which `table_op_shape` needs after them; the
//! kernel lemmas `va_4k_valid_implies_one_page_range_wf` and `va_2m_valid_implies_va_4k_valid` give it from the enter pres
//! (`pci_bar_enter_implies_one_page_range_wf`; G24 in `u_gaps.md`, closed by 0358fb3c).
use vstd::prelude::*;
use crate::*;
use crate::family_new_container::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::kill_frame::*;
use crate::family_kill::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_map_1g::*;
use crate::bounds::*;
use crate::run_queue::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use veriflat_map_4k::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;

verus! {
pub open spec fn pci_bar_label(l: StepLabel) -> bool {
    ||| l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit
    ||| l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush || l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit
    ||| l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed || l is UnmapPciBar4kExit
    ||| l is UnmapPciBar2mHide || l is UnmapPciBar2mFlush || l is UnmapPciBar2mFlushed || l is UnmapPciBar2mExit
}

/// The progress of a BAR call.
pub open spec fn pci_bar_progress(p: SyscallProgress) -> bool { p is MapPciBar4k || p is MapPciBar2m || p is UnmapPciBar4k || p is UnmapPciBar2m }

/// `c` is inside a BAR call: its cpu is write-locked and its running thread records the call's progress.
pub open spec fn in_pci_bar(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_array[c as int].lock_state is WriteLocked
    &&& u.cpu_array[c as int].current_thread is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& pci_bar_progress(cur_thread(u, c).syscall_progress->Some_0)
}

/// Some step of `c` inside a BAR call is enabled: a map exit, or an unmap flush or exit.
pub open spec fn pci_bar_next_pre(u: KernelU, c: CpuId) -> bool {
    let p = cur_thread(u, c).syscall_progress->Some_0;
    ||| map_pci_bar_4k_exit_step_pre(u, c, p->MapPciBar4k_va) || map_pci_bar_2m_exit_step_pre(u, c, p->MapPciBar2m_va)
    ||| unmap_pci_bar_4k_flush_step_pre(u, c) || unmap_pci_bar_4k_exit_step_pre(u, c) || unmap_pci_bar_2m_flush_step_pre(u, c) || unmap_pci_bar_2m_exit_step_pre(u, c)
}

/// One call with its arguments.
pub ghost enum PciBarCall {
    Map4k { slot: usize, page_index: usize, va: VAddr }, Map2m { slot: usize, index: usize, va: VAddr }, Unmap4k { va: VAddr }, Unmap2m { va: VAddr },
}

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: the success trace, or nothing on failure.
pub open spec fn pci_bar_call_trace_ok(call: PciBarCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        PciBarCall::Map4k { slot, page_index, va } => t.len() == 0 || map_pci_bar_4k_syscall_trace(t, c, slot, page_index, va),
        PciBarCall::Map2m { slot, index, va } => t.len() == 0 || map_pci_bar_2m_syscall_trace(t, c, slot, index, va),
        PciBarCall::Unmap4k { va } => t.len() == 0 || unmap_pci_bar_4k_syscall_trace(t, c, va),
        PciBarCall::Unmap2m { va } => t.len() == 0 || unmap_pci_bar_2m_syscall_trace(t, c, va),
    }
}

pub open spec fn pci_bar_call_bound(call: PciBarCall) -> nat {
    match call {
        PciBarCall::Map4k { slot, page_index, va } => 5,
        PciBarCall::Map2m { slot, index, va } => NUM_CPUS as nat + 4,
        PciBarCall::Unmap4k { va } => NUM_CPUS as nat + 3,
        PciBarCall::Unmap2m { va } => NUM_CPUS as nat + 3,
    }
}

pub proof fn pci_bar_call_trace_ok_implies_len_bounded(call: PciBarCall, t: Seq<KernelStep>, c: CpuId)
    requires pci_bar_call_trace_ok(call, t, c),
    ensures t.len() <= pci_bar_call_bound(call),
{
    if t.len() > 0 {
        match call {
            PciBarCall::Map4k { slot, page_index, va } => map_pci_bar_4k_syscall_trace_implies_len_bounded(t, c, slot, page_index, va),
            PciBarCall::Map2m { slot, index, va } => map_pci_bar_2m_syscall_trace_implies_len_bounded(t, c, slot, index, va),
            PciBarCall::Unmap4k { va } => unmap_pci_bar_4k_syscall_trace_implies_len_bounded(t, c, va),
            PciBarCall::Unmap2m { va } => unmap_pci_bar_2m_syscall_trace_implies_len_bounded(t, c, va),
        }
    }
}

/// A BAR step of `d` keeps every other cpu and every object lock, and `d` is outside every syscall or inside a BAR call before
/// and after it.
pub proof fn pci_bar_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pci_bar_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        cpu_outside(u, d) || in_pci_bar(u, d), cpu_outside(u2, d) || in_pci_bar(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_array[d as int];
    let changed = u.container_map.dom().filter(|c: RwLockContainerPtr| u.container_map[c] != u2.container_map[c]);
    match l {
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); },
        StepLabel::MapPciBar4kExit { bar_slot, page_index } => { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => {
            reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) implies u2.container_map[c].lock_state == u.container_map[c].lock_state
                && u2.container_map[c].pcid_allocator_lock == u.container_map[c].pcid_allocator_lock && u2.container_map[c].free_pcids == u.container_map[c].free_pcids by {
                if u.container_map[c] != u2.container_map[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::MapPciBar2mExit { bar_slot, chunk_index } => { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { va } => { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); },
        StepLabel::UnmapPciBar4kExit { pci_function } => { reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { va } => { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { pci_function } => { reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_array[x as int] == u.cpu_array[x as int] && (u.cpu_array[x as int].current_thread is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_array[x as int];
        if ux.current_thread is Some && ux.current_thread == ud.current_thread { assert(u.thread_map[ux.current_thread->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_array[x as int] == u.cpu_array[x as int]); };
}

/// A BAR step keeps the kill frame: it changes only its own cpu, thread, and process's page table, and the quotas and cpu set
/// of containers.
pub proof fn pci_bar_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pci_bar_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    pci_bar_step_implies_frame(u, u2, l, d);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    match l {
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); },
        StepLabel::MapPciBar4kExit { bar_slot, page_index } => { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::MapPciBar2mExit { bar_slot, chunk_index } => { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { va } => { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); },
        StepLabel::UnmapPciBar4kExit { pci_function } => { reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { va } => { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { pci_function } => { reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thread_map.dom().contains(t) { assert(thread_wf_at(u.thread_map[t])); }
    };
}

/// A BAR step touches no run queue and no cpu's running thread.
pub proof fn pci_bar_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pci_bar_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let changed = u.container_map.dom().filter(|c: RwLockContainerPtr| u.container_map[c] != u2.container_map[c]);
    match l {
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); },
        StepLabel::MapPciBar4kExit { bar_slot, page_index } => { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => {
            reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c)
                implies u2.container_map[c].scheduler == u.container_map[c].scheduler && u2.container_map[c].cpu_set_killed == u.container_map[c].cpu_set_killed by {
                if u.container_map[c] != u2.container_map[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::MapPciBar2mExit { bar_slot, chunk_index } => { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { va } => { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); },
        StepLabel::UnmapPciBar4kExit { pci_function } => { reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { va } => { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { pci_function } => { reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
}

/// A BAR step keeps the run-queue invariant and the cpu frame, and leaves every waiting thread where it was.
pub proof fn pci_bar_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), pci_bar_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    pci_bar_step_implies_sched_frame(u, u2, l, d);
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// The 2M windows of the one-page range at `va`, once it is well formed, are the window of `va` alone.
pub proof fn one_page_range_wf_implies_windows_are_window_of(va: VAddr)
    requires spec_va_range_4k(va, 1).wf(),
    ensures
        va_range_2m_windows(spec_va_range_4k(va, 1)).contains(window_of(va)), spec_v2l2index(window_of(va).va) == spec_v2l2index(va),
        forall|w: WindowVa| #![trigger va_range_2m_windows(spec_va_range_4k(va, 1)).contains(w)] va_range_2m_windows(spec_va_range_4k(va, 1)).contains(w) ==> w == window_of(va),
{
    let r = spec_va_range_4k(va, 1);
    r.wf_implies_view_index_is_start_plus_offset();
    assert(r.view()[0] == spec_va_add_range_4k(va, 0usize));
    va_range_2m_windows_contains_window_of_first_n_pages(r, 1);
    assert(va_range_2m_windows(r).contains(window_of(r.view()[0])));
    assert forall|w: WindowVa| #![trigger va_range_2m_windows(spec_va_range_4k(va, 1)).contains(w)] va_range_2m_windows(spec_va_range_4k(va, 1)).contains(w) implies w == window_of(va) by {
        spec_va_2m_valid_index_roundtrip(w.va);
        assert(w.va == window_of(va).va);
    };
}

/// A map enter step of a BAR call has a `va` whose one-page 4K range is well formed.
pub proof fn pci_bar_enter_implies_one_page_range_wf(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires labeled_step(l, u, u2, d),
    ensures l is MapPciBar4kEnter ==> spec_va_range_4k(l->MapPciBar4kEnter_va, 1).wf(), l is MapPciBar2mEnter ==> spec_va_range_4k(l->MapPciBar2mEnter_va, 1).wf(),
{
    match l {
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => { reveal(map_pci_bar_4k_enter_step_pre); va_4k_valid_implies_one_page_range_wf(va); },
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => {
            reveal(map_pci_bar_2m_enter_step_pre);
            va_2m_valid_implies_va_4k_valid(va);
            va_4k_valid_implies_one_page_range_wf(va);
        },
        _ => {},
    }
}

/// A BAR step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and every IOMMU table.
pub proof fn pci_bar_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        pci_bar_label(l),
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    pci_bar_enter_implies_one_page_range_wf(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    pci_bar_step_implies_frame(u, u2, l, d);
    pci_bar_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_proc;
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && op_holds_range_windows(u, d)); }
    match l {
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => {
            reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step);
            one_page_range_wf_implies_windows_are_window_of(va);
        },
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => {
            reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step);
            one_page_range_wf_implies_windows_are_window_of(va);
        },
        StepLabel::MapPciBar4kDirectory => {
            reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step);
            let va = table_progress(u, d)->MapPciBar4k_va;
            one_page_range_wf_implies_windows_are_window_of(va);
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) && !table_windows(u, p0).dom().contains(w)
                implies (table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d })) == va_range_2m_windows(table_range(u, d)).contains(w)
                    && (table_windows(u2, p0)[w] is Unlocked || table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d })) by {
                if va_range_2m_windows(table_range(u, d)).contains(w) { assert(w == window_of(va)); }
            };
        },
        StepLabel::MapPciBar4kExit { bar_slot, page_index } => { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mDirectory => {
            reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step);
            let va = table_progress(u, d)->MapPciBar2m_va;
            one_page_range_wf_implies_windows_are_window_of(va);
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) && !table_windows(u, p0).dom().contains(w)
                implies (table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d })) == va_range_2m_windows(table_range(u, d)).contains(w)
                    && (table_windows(u2, p0)[w] is Unlocked || table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d })) by {
                if va_range_2m_windows(table_range(u, d)).contains(w) { assert(w == window_of(va)); }
            };
        },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::MapPciBar2mExit { bar_slot, chunk_index } => { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { va } => { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); },
        StepLabel::UnmapPciBar4kExit { pci_function } => { reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { va } => { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { pci_function } => { reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
    assert(table_present(u, p0) && table_present(u2, p0));
    assert forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 implies table_view(u2, p) == table_view(u, p) && table_maps(u2, p) == table_maps(u, p) by {};
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by { assert(table_view(u2, p) == table_view(u, p)); };
    writer_or_unlocked_implies_windows_free(u, d, p0);
    assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies table_windows(u2, p0)[w] is Unlocked
        || table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d }) && table_op(u2, d) && table_windowed(u2, d) && va_range_2m_windows(table_range(u2, d)).contains(w) by {
        if table_windows(u, p0).dom().contains(w) {}
    };
    if table_op(u2, d) {
        assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, d)).contains(w)] table_windowed(u2, d) && va_range_2m_windows(table_range(u2, d)).contains(w)
            && table_windows(u2, p0).dom().contains(w) implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d }) by {
            if table_windows(u, p0).dom().contains(w) {}
        };
    }
    writer_step_implies_locks_consistent_kept(u, u2, d, p0);
    writer_step_implies_vas_kept(u, u2, d, p0);
    writer_step_implies_fill_quota_kept(u, u2, d, p0);
    views_kept_off_writers_implies_fill_quota_2m_kept(u, u2, d, p0);
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p)
        implies u2.process_map.dom().contains(p) && u2.process_map[p].iommu_table == u.process_map[p].iommu_table by {};
}

/// Never blocked inside a BAR call: a map call can always exit, and an unmap call can flush until it records the flush and
/// then exit, holding only its own locks.
pub proof fn table_invariants_implies_pci_bar_never_blocked(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), pagetable_locks_consistent(u), in_pci_bar(u, c),
    ensures pci_bar_next_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_exit_step_pre);
    reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_exit_step_pre);
    assert(table_op(u, c)); assert(table_op_holds_locks(u, c) && table_op_shape(u, c));
    assert(u.thread_map.dom().contains(u.cpu_array[c as int].current_thread->Some_0));
}
} // verus!
