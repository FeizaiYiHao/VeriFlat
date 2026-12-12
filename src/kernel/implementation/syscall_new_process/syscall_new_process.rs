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
/// Creates a child process of the running process in its container, shares the running process's `len` 4K pages from `va` into
/// it at the same addresses, and starts its first thread with `initial_regs` and no endpoint. The result is
/// `new_process_syscall_result` of the state at entry, with the fresh pointers in `SuccessPairUsize`.
pub fn syscall_new_process(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize, initial_regs: &Registers) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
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
        new_process_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, len, *initial_regs, None, false, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret is SuccessPairUsize ==> {
            let child_prc_ptr = ret->SuccessPairUsize_value1;
            let thrd_ptr = ret->SuccessPairUsize_value2;
            let source_range = spec_va_range_4k(va, len);
            &&& len > 0
            &&& source_range.wf()
            &&& final(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_prc_ptr
        },
        (ret is SuccessPairUsize) == (new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, len, None, false) is Success),
        !(ret is SuccessPairUsize) ==> ret == new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, len, None, false),
{ syscall_new_process_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, None, false, initial_regs) }
}
