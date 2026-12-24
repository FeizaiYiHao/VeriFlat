//! Per-call step bounds for `syscall_thread_exit`, `syscall_kill_process`, and the BAR map and unmap syscalls.
//!
//! The BAR syscalls (`syscall_map_pci_bar_4k`, `_2m`, `syscall_unmap_pci_bar_4k`, `_2m`) are not in the world; their
//! complete trace specs bound their length, which the theorems read out.
//!
//! `thread_exit` (round 13): the trace spec carries the bound its exec contract fixes at entry,
//! `thread_exit_step_bound(k, cpu_id) = process_tables_step_bound() + 39 + 34 * thread_exit_entry_call_depth(k, cpu_id)`,
//! so the theorem only reads it out.
//!
//! `kill_process`: the table-phase steps are bounded by the kernel relative to the retired targets; the other steps stay
//! relative to the trace.
//!
//! Round 24: the killed-thread reclaim steps of both calls are world labels. Each is a middle step of its call's partial
//! trace (`kill_reclaim_step_implies_middle_step`, `exit_reclaim_step_implies_middle_step`), so the bounds above count it:
//! within `thread_exit_step_bound`, whose `34 * thread_exit_entry_call_depth` part pays for the chain of killed callers the
//! exiting thread takes over, and within `kill_process_other_count` (or the table-phase count) for a kill.
use vstd::prelude::*;
use crate::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use crate::family_kill::kill_reclaim_label;
use crate::family_exit::exit_reclaim_label;
use crate::kill_own::kill_reclaim_label_implies_reclaim_step;
use crate::exit_own::exit_reclaim_label_implies_reclaim_step;

verus! {

// ---------------------------------------------------------------------------------------------------------------------
// thread_exit.

/// Per-call bound of `syscall_thread_exit`: its complete trace records at most the bound its exec contract fixes at entry,
/// `thread_exit_step_bound(*old(krnl), cpu_id)`, whether or not the thread exits.
pub proof fn thread_exit_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, c: CpuId, bound: nat)
    requires thread_exit_syscall_trace(trace, pre, post, c, bound),
    ensures trace.len() <= bound,
{ reveal(thread_exit_syscall_trace); }

// ---------------------------------------------------------------------------------------------------------------------
// kill_process.

/// Steps after the first outside the table phase: walking, locking and marking, and the thread stage.
pub open spec fn kill_process_other_count(t: Seq<KernelStep>, c: CpuId) -> nat
    decreases t.len(),
{ if t.len() <= 1 { 0 } else { kill_process_other_count(t.drop_last(), c) + if kill_process_table_phase_step(t.last(), c) { 0nat } else { 1nat } } }

proof fn kill_process_len_implies_phase_counts(t: Seq<KernelStep>, c: CpuId)
    requires 1 <= t.len(),
    ensures t.len() == 1 + kill_process_table_count(t, c) + kill_process_other_count(t, c),
    decreases t.len(),
{
    reveal(kill_process_table_count);
    if t.len() > 1 { kill_process_len_implies_phase_counts(t.drop_last(), c); }
}

/// Per-call bound of `syscall_kill_process`, relative to the retired targets and the steps outside the table phase.
/// Its right-hand side still counts steps of the trace because no bound is fixed at entry. A victim's chain of killed
/// callers is bounded only by its head's call depth when the walk locks it, and other cpus can raise that depth by IPC
/// calls before then.
pub proof fn kill_process_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, c: CpuId, child_index: usize)
    requires kill_process_syscall_trace(trace, pre, post, c, child_index, true),
    ensures
        trace.len() <= 2 + process_tables_step_bound() * kill_process_retire_count(trace.drop_last(), c) + kill_process_other_count(trace.drop_last(), c),
{
    reveal(kill_process_syscall_trace); reveal(kill_process_partial_trace);
    kill_process_len_implies_phase_counts(trace.drop_last(), c);
}

/// A reclaim world step of a killer is a middle step of `kill_process_partial_trace`, which the bound above counts.
pub proof fn kill_reclaim_step_implies_middle_step(u: KernelU, u2: KernelU, l: StepLabel, c: CpuId)
    requires kill_reclaim_label(l), labeled_step(l, u, u2, c),
    ensures kill_process_middle_step(KernelStep { old_u: u, new_u: u2 }, c),
{ kill_reclaim_label_implies_reclaim_step(u, u2, l, c); }

/// A reclaim world step of an exiting cpu is a middle step of `thread_exit_partial_trace`, which the bound above counts.
pub proof fn exit_reclaim_step_implies_middle_step(u: KernelU, u2: KernelU, l: StepLabel, c: CpuId)
    requires exit_reclaim_label(l), labeled_step(l, u, u2, c),
    ensures thread_exit_middle_step(KernelStep { old_u: u, new_u: u2 }, c),
{ exit_reclaim_label_implies_reclaim_step(u, u2, l, c); }

// ---------------------------------------------------------------------------------------------------------------------
// kill_container.

proof fn kill_container_len_implies_phase_counts(t: Seq<KernelStep>, c: CpuId)
    requires 1 <= t.len(),
    ensures
        t.len() == 1 + kill_container_table_count(t, c) + kill_container_other_count(t, c) + kill_container_own_count(t, c) + kill_container_page_move_count(t, c),
    decreases t.len(),
{
    reveal(kill_container_table_count); reveal(kill_container_other_count); reveal(kill_container_own_count); reveal(kill_container_page_move_count);
    if t.len() > 1 { kill_container_len_implies_phase_counts(t.drop_last(), c); }
}

/// A middle step at a container stage is a step of `kill_container` itself: at a container stage the record of the process
/// kill is not there, so no step of `kill_process` starts.
pub proof fn kill_container_ctn_stage_middle_step_is_own_step(step: KernelStep, c: CpuId)
    requires kill_container_middle_step(step, c), kill_container_own_stage_step(step, c),
    ensures kill_container_middle_step_pre(step.old_u, c), !kill_process_middle_step(step, c),
{ reveal(kill_process_middle_step_pre); }

/// Per-call count of `syscall_kill_container`: after its container lock step, the trace from entering splits into the
/// kernel's table steps, other process-stage steps and own-stage steps, and the free page moves.
pub proof fn kill_container_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, c: CpuId, child_index: usize)
    requires kill_container_syscall_trace(trace, pre, post, c, child_index, RetValueType::Success),
    ensures
        trace.len() == 3 + kill_container_table_count(trace.subrange(1, trace.len() - 1), c) + kill_container_other_count(trace.subrange(1, trace.len() - 1), c)
            + kill_container_own_count(trace.subrange(1, trace.len() - 1), c) + kill_container_page_move_count(trace.subrange(1, trace.len() - 1), c),
{
    reveal(kill_container_syscall_trace); reveal(kill_container_entered_trace); reveal(kill_container_partial_trace);
    let entered = trace.subrange(1, trace.len() as int);
    assert(entered.drop_last() =~= trace.subrange(1, trace.len() - 1));
    kill_container_len_implies_phase_counts(trace.subrange(1, trace.len() - 1), c);
}

/// With the count clauses of `kill_container_entered_trace` (G39), the container kill's length is bounded per retired
/// process, per retired container, per thread taken from a process, and per killed-thread reclaim step, plus its container
/// lock step; only the last term is a count of a class of steps.
pub proof fn kill_container_syscall_trace_table_clause_implies_len_bounded(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, c: CpuId, child_index: usize)
    requires kill_container_syscall_trace(trace, pre, post, c, child_index, RetValueType::Success),
    ensures
        trace.len() <= 3 + (3 * process_tables_step_bound() + 2) * kill_container_retire_count(trace.subrange(1, trace.len() - 1), c)
            + (NUM_CPUS + 6 + 3 * NUM_PAGES) * kill_container_ctn_retire_count(trace.subrange(1, trace.len() - 1), c)
            + 35 * kill_container_thread_count(trace.subrange(1, trace.len() - 1), c) + kill_container_reclaim_count(trace.subrange(1, trace.len() - 1), c),
{
    kill_container_syscall_trace_implies_len_bounded(trace, pre, post, c, child_index); reveal(kill_container_syscall_trace); reveal(kill_container_entered_trace);
    let entered = trace.subrange(1, trace.len() as int);
    assert(entered.drop_last() =~= trace.subrange(1, trace.len() - 1));
    let r = kill_container_retire_count(trace.subrange(1, trace.len() - 1), c);
    let q = kill_container_ctn_retire_count(trace.subrange(1, trace.len() - 1), c);
    assert((3 * process_tables_step_bound() + 2) * r == 3 * process_tables_step_bound() * r + 2 * r) by (nonlinear_arith);
    assert((NUM_CPUS + 6 + 3 * NUM_PAGES) * q == (NUM_CPUS + 6) * q + 3 * NUM_PAGES * q) by (nonlinear_arith);
}

// ---------------------------------------------------------------------------------------------------------------------
// BAR map and unmap.

/// A successful 4K BAR map records at most five steps: enter, one directory step per missing L4, L3, and L2 entry, and exit.
pub proof fn map_pci_bar_4k_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, c: CpuId, slot: usize, page_index: usize, va: VAddr)
    requires map_pci_bar_4k_syscall_trace(trace, c, slot, page_index, va),
    ensures trace.len() <= 5,
{ reveal(map_pci_bar_4k_syscall_trace); }

/// A successful 2M BAR map records at most `NUM_CPUS + 4` steps: enter, its directory and empty-L1 steps, and exit.
pub proof fn map_pci_bar_2m_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, c: CpuId, slot: usize, index: usize, va: VAddr)
    requires map_pci_bar_2m_syscall_trace(trace, c, slot, index, va),
    ensures trace.len() <= NUM_CPUS + 4,
{ reveal(map_pci_bar_2m_syscall_trace); }

/// A successful 4K BAR unmap records at most `NUM_CPUS + 3` steps: hide, one TLB flush per cpu, flushed, and exit.
pub proof fn unmap_pci_bar_4k_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, c: CpuId, va: VAddr)
    requires unmap_pci_bar_4k_syscall_trace(trace, c, va),
    ensures trace.len() <= NUM_CPUS + 3,
{ reveal(unmap_pci_bar_4k_syscall_trace); }

/// A successful 2M BAR unmap records at most `NUM_CPUS + 3` steps: hide, one TLB flush per cpu, flushed, and exit.
pub proof fn unmap_pci_bar_2m_syscall_trace_implies_len_bounded(trace: Seq<KernelStep>, c: CpuId, va: VAddr)
    requires unmap_pci_bar_2m_syscall_trace(trace, c, va),
    ensures trace.len() <= NUM_CPUS + 3,
{ reveal(unmap_pci_bar_2m_syscall_trace); }

} // verus!
