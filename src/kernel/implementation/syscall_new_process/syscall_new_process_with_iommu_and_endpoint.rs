use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::other_threads_holdings_kept;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::syscall_new_process_spec::*;
use super::syscall_new_process_common::syscall_new_process_shared_body;

verus! {
pub fn syscall_new_process_with_iommu_and_endpoint(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, ep_idx: EndpointIdx, initial_regs: &Registers) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(ep_idx),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        !(ret is SuccessPairUsize || ret is SuccessThreeUsize) ==> other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, range, *initial_regs, Some(ep_idx), true, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret is SuccessThreeUsize ==> {
            let current_thrd_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
            let ctn_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container;
            let child_ptr = ret->SuccessThreeUsize_value1;
            let iommu_table_ptr = ret->SuccessThreeUsize_value2;
            let thrd_ptr = ret->SuccessThreeUsize_value3;
            let source_range = spec_va_range_4k(va, range);
            &&& range > 0
            &&& source_range.wf()
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.wf()
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(ep_idx) is Some
            &&& final(krnl).prc_mp.dom().contains(child_ptr)
            &&& final(krnl).prc_mp.spec_index(child_ptr).view().iommu_table == Some(iommu_table_ptr)
            &&& final(krnl).it_mp.dom().contains(iommu_table_ptr)
            &&& final(krnl).it_mp.spec_index(iommu_table_ptr).view().is_empty()
            &&& final(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_ptr
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.wf()
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(ep_idx)
        },
        (ret is SuccessThreeUsize) == (new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, Some(ep_idx), true) is Success),
        !(ret is SuccessThreeUsize) ==> ret == new_process_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, Some(ep_idx), true),
{ syscall_new_process_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, Some(ep_idx), true, initial_regs) }
}
