use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::syscall_new_process_common::syscall_new_process_shared_body;
use super::syscall_new_process_spec::*;

verus! {
/// As `syscall_new_process`; the child's first thread holds, in descriptor 0, the endpoint of the running thread's descriptor
/// `edp_idx`.
pub fn syscall_new_process_with_endpoint(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize, edp_idx: EndpointIdx, initial_regs: &Registers, uses_fp: bool) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(edp_idx),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_with_endpoint_syscall_ensures(old(krnl), final(krnl),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, va, len, *initial_regs, uses_fp, edp_idx, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{ syscall_new_process_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, Some(edp_idx), false, initial_regs, uses_fp) }
}
