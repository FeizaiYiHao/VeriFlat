use vstd::prelude::*;
use crate::*;

verus! {
/// The IPC wake-up of a peer onto shard `(sched_ptr, wake_cpu_id)`, which this thread write-holds: when `wake_cpu_id`
/// is another cpu, raise the wake-up vector on it (`ipi_wake_under_work_lock`), so that a halted `wake_cpu_id` looks at
/// its shard after this section. Called before the peer is queued.
pub(super) fn ipc_wake_peer_cpu(krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, wake_cpu_id), TypedLockMode::Write),
    ensures
        final(krnl).inv(),
        *final(krnl) == (KernelK { cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
        cpu_op_unchanged_or_wake_raised(old(krnl).cpu_op.view(), final(krnl).cpu_op.view(), wake_cpu_id),
        wake_cpu_id == cpu_id ==> final(krnl).cpu_op == old(krnl).cpu_op,
        wake_cpu_id != cpu_id ==> !cpu_halting(final(krnl).cpu_op.view(), wake_cpu_id),
{
    if wake_cpu_id != cpu_id {
        let ghost pre_send = *krnl;
        ipi_wake_under_work_lock(wake_cpu_id, Ghost(KernelObjId::SchedulerShard(sched_ptr, wake_cpu_id)), Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx));
        proof { ipi_wake_under_work_lock_implies_inv_preserved(pre_send, *krnl, wake_cpu_id); }
    }
}
}
