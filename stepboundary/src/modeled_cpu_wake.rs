//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// Uses the actual held target CPU and does not require an invariant at the partial online cut.
pub fn wake_remote_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId,
    Tracked(lctx): Tracked<&LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id != lctx.cpu_id(),
        lctx.kernel_view_locking_state() is Release,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Idle,
        old(krnl).cpu_op.view().view().len() == NUM_CPUS,
        old(krnl).cpu_op.view().view()[cpu_id as int] is Off,
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == lctx.thread_id(),
        cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_arr.wake_remote(cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx), cpu_lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// The wake IPI changes only its actor-write-held target from Off to Idle.
pub fn wake_ipi_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, target: CpuId, perm: Tracked<&KernelCallPerm>, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        index_valid(NUM_CPUS, target),
        target != lctx.cpu_id(),
        old(krnl).cpu_arr.spec_index(target).view().wlocked_by(lctx),
        old(krnl).cpu_op.view().view().len() == NUM_CPUS,
        old(krnl).cpu_op.view().view()[target as int] is Off,
        perm.view().cpu_id() == target,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    ipi_wake(target, Tracked(krnl.cpu_op.borrow_mut()), perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
}

}
