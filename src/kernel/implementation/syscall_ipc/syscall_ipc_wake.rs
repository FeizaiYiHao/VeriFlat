use vstd::prelude::*;
use crate::*;

verus! {
/// The IPC wake-up of a peer onto shard `(sched_ptr, wake_cpu_id)`, which this thread write-holds, after the section's last
/// acquisition: it ends the Acquire phase and, when `wake_cpu_id` is another cpu, sends it the wake-up IPI
/// (`ipi_wake_for_work`), so that a halted `wake_cpu_id` looks at its shard after this section. Called before the peer is
/// queued. Afterwards `wake_cpu_id` is not an Idle cpu halting with no vector pending: it received the vector, or it does
/// not exist and stays Off.
pub(super) fn ipc_wake_peer_cpu(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        old(lctx).lock_phase() is Acquire,
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, wake_cpu_id), TypedLockMode::Write),
    ensures
        final(krnl).inv(),
        *final(krnl) == (KernelK { cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
        cpu_op_unchanged_or_wake_raised(old(krnl).cpu_op.view(), final(krnl).cpu_op.view(), wake_cpu_id),
        wake_cpu_id == cpu_id ==> final(krnl).cpu_op == old(krnl).cpu_op,
        wake_cpu_id != cpu_id ==> !(final(krnl).cpu_op.view().view()[wake_cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(final(krnl).cpu_op.view(), wake_cpu_id)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
{
    proof { lctx.enter_kernel_view_release(); }
    if wake_cpu_id != cpu_id {
        let ghost pre_send = *krnl;
        ipi_wake_for_work(wake_cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&*lctx));
        proof {
            ipi_wake_for_work_implies_inv_preserved(pre_send, *krnl, wake_cpu_id);
            cpu_op_wf_at(pre_send.cpu_op.view().view(), pre_send.cpu_arr, wake_cpu_id);
        }
    }
}
}
