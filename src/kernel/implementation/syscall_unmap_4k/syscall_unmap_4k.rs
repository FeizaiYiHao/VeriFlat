use vstd::prelude::*;
use crate::*;
use super::syscall_unmap_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_unmap_4k_trace::unmap_4k_lock_rejected_result_from_k;
use super::syscall_unmap_4k_pagetable::unmap_4k_lock_pagetable_and_unmap;

verus! {
/// Unmap 4K pages from the running process. Success records an entering step that write-locks the
/// cpu and thread, read-locks the pagetable and write-locks the existing 2M windows of the range; one step per
/// cleared leaf, flushed cpu TLB, recorded flush, or quota refund; and an exiting step that releases
/// them all. Inside the 2M windows of the range only its pages change. Failure records no step. The
/// result is `unmap_4k_syscall_result` of the state at entry.
pub fn syscall_unmap_4k(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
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
        unmap_4k_syscall_post(old(krnl), final(krnl), final(steps).view(), cpu_id, va, len, ret),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if len == 0 || len > usize::MAX / 4096usize || !va_4k_valid(va) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let span = len * 4096usize;
    if va >= usize::MAX - span || !va_4k_range_valid(va, len) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let locked = match unmap_4k_lock_current_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Ok(e) => e,
        Err(r) => {
            proof { unmap_4k_lock_rejected_result_from_k(&*old(krnl), cpu_id, va, len, r); }
            return r;
        },
    };
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(thread_perm) = locked.thread_lock_perm;
    unmap_4k_lock_pagetable_and_unmap(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, locked.process_ptr, locked.thread_ptr, Ghost(*old(lctx)), Tracked(cpu_perm),
        Tracked(thread_perm))
}
}
