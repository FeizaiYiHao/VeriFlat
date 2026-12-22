use vstd::prelude::*;
use crate::*;
use super::syscall_new_process_share_pcid_common::syscall_new_process_share_pcid_body;
use super::syscall_new_process_share_pcid_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_share_pcid_trace::new_process_share_pcid_child_pcid_from_k;

verus! {
/// Creates a child process of the running process in its container with the running process's PCID, shares the running
/// process's `len` 4K pages from `va` into it at the same addresses, and starts its first thread with `initial_regs`, using floating
/// point when `uses_fp`. The result is `new_process_share_pcid_syscall_result` of the state at entry, with the fresh pointers in
/// `SuccessPairUsize`.
pub fn syscall_new_process_share_pcid(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize, initial_regs: &Registers, uses_fp: bool) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_share_pcid_syscall_ensures(old(krnl), final(krnl), final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            cpu_id, va, len, *initial_regs, uses_fp, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    let ret = syscall_new_process_share_pcid_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, initial_regs, uses_fp);
    proof { new_process_share_pcid_child_pcid_from_k(old(krnl), &*krnl, cpu_id, ret); }
    ret
}
}
