use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::syscall_new_process_spec::*;
use super::syscall_new_process_common::syscall_new_process_shared_body;

verus! {
/// As `syscall_new_process_with_endpoint`; the child also gets an empty IOMMU table, and success is `SuccessThreeUsize`.
pub fn syscall_new_process_with_iommu_and_endpoint(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize, edp_idx: EndpointIdx, initial_regs: &Registers) -> (ret: RetValueType)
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
        new_process_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, len, *initial_regs, Some(edp_idx), true, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret is SuccessThreeUsize ==> {
            let current_thrd_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
            let child_prc_ptr = ret->SuccessThreeUsize_value1;
            let it_ptr = ret->SuccessThreeUsize_value2;
            let thrd_ptr = ret->SuccessThreeUsize_value3;
            let source_range = spec_va_range_4k(va, len);
            let current_descriptors = old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors;
            let thread = final(krnl).thrd_mp.spec_index(thrd_ptr).view();
            &&& len > 0
            &&& source_range.wf()
            &&& current_descriptors.wf()
            &&& current_descriptors.spec_index(edp_idx) is Some
            &&& final(krnl).prc_mp.dom().contains(child_prc_ptr)
            &&& final(krnl).prc_mp.spec_index(child_prc_ptr).view().iommu_table == Some(it_ptr)
            &&& final(krnl).it_mp.dom().contains(it_ptr)
            &&& final(krnl).it_mp.spec_index(it_ptr).view().is_empty()
            &&& final(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& thread.state is SCHEDULED
            &&& thread.owning_proc == child_prc_ptr
            &&& thread.endpoint_descriptors.wf()
            &&& thread.endpoint_descriptors.spec_index(0) == current_descriptors.spec_index(edp_idx)
        },
        (ret is SuccessThreeUsize) == (new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, len, Some(edp_idx), true) is Success),
        !(ret is SuccessThreeUsize) ==> ret == new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, len, Some(edp_idx), true),
{ syscall_new_process_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, Some(edp_idx), true, initial_regs) }
}
