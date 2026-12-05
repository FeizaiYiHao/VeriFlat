use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::syscall_new_process_share_pcid_common::syscall_new_process_share_pcid_shared_body;
use super::syscall_new_process_share_pcid_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_share_pcid_trace::new_process_share_pcid_syscall_spec_from_k;

verus! {
pub fn syscall_new_process_share_pcid(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, initial_regs: &Registers) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_share_pcid_syscall_post(old(krnl), final(krnl), final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            cpu_id, va, range, *initial_regs, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),

{
    let ret = syscall_new_process_share_pcid_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, None, false, initial_regs);
    proof { new_process_share_pcid_syscall_spec_from_k(old(krnl), &*krnl, steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, va, range, *initial_regs, ret); }
    ret
}
}
