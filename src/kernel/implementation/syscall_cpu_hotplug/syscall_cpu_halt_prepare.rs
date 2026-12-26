use vstd::prelude::*;
use crate::*;

verus! {
pub enum HaltPrepareResult {
    /// The Idle cpu left its kernel step with its interrupt flag clear; the trap layer halts it next
    /// (`halt_until_interrupt`).
    Ready,
    /// The attempt could not take the own cpu lock: the cpu carries a killer's mark.
    Refused,
}

/// The last kernel step of an idle-loop iteration in which every other step looked and found nothing: under its own lock
/// the Idle cpu leaves its kernel step with its interrupt flag still clear, so that the trap layer's `sti; hlt` follows with
/// interrupts off since this step, and no interrupt can be taken and consumed in between. `Refused` when a killer marked the
/// cpu, without taking the lock. No outcome changes a kernel object or is a U step.
pub fn cpu_halt_prepare(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId) -> (ret: HaltPrepareResult)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Idle,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
        kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl)),
        (ret is Refused) == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        ret is Ready ==> final(krnl).cpu_op.view().view()[cpu_id as int] is Idle && !final(krnl).cpu_op.view().irq()[cpu_id as int].interrupts_on
            && !final(krnl).cpu_op.view().irq()[cpu_id as int].halted,
        forall|any_cpu_id: CpuId| #![trigger final(krnl).cpu_arr.spec_index(any_cpu_id)]
            index_valid(NUM_CPUS, any_cpu_id) ==> final(krnl).cpu_arr.spec_index(any_cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(any_cpu_id).view().view().view(),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    proof { steps.rebase_snapshot_k_if_unchanged(&*krnl); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }
    let cpu_lock_res = krnl.wlock_own_cpu(cpu_id, Tracked(&mut *lctx));
    if cpu_lock_res.is_none() {
        proof { no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx); enter_kernel_view_release_preserving_lock_alignments(&*krnl, lctx); }
        return HaltPrepareResult::Refused;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); cpu_interrupt_state_wf_at(krnl.cpu_op.view().view(), krnl.cpu_op.view().irq(), cpu_id); }
    release_cpu_and_finish_syscall_interrupts_off(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
    proof {
        assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(*old(krnl))) by {
            assert(krnl.cpu_op.view().view() =~= old(krnl).cpu_op.view().view()); kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
        };
    }
    HaltPrepareResult::Ready
}
}
