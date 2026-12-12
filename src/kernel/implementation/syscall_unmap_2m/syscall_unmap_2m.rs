use vstd::prelude::*;
use crate::*;
use super::syscall_unmap_2m_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_unmap_2m_trace::unmap_2m_lock_rejected_result_from_k;
use super::syscall_unmap_2m_pagetable::unmap_2m_lock_pagetable_and_unmap;

verus! {
/// Unmap 2M pages from the running process. Success records an entering step that write-locks the cpu and thread, read-locks
/// the pagetable and write-locks the 2M windows of the range; one step per cleared leaf, flushed cpu TLB, recorded flush, or
/// quota refund; and an exiting step that releases them all. Failure records no step. The result is `unmap_2m_syscall_result`
/// of the state at entry, which is returned as the ghost.
pub fn syscall_unmap_2m(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize)
    -> (ret: (RetValueType, Ghost<KernelU>))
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
        ret.1.view() == kernel_k_to_kernel_u(*old(krnl)),
        ret.0 == unmap_2m_syscall_result(ret.1.view(), cpu_id, va, len),
        !(ret.0 is Success) ==> final(steps).view().len() == 0,
        ret.0 is Success ==> unmap_2m_syscall_trace(final(steps).view(), cpu_id, va, len),
        ret.0 is Success ==> {
            let prc_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process->Some_0;
            let pt_ptr = old(krnl).prc_mp.spec_index(prc_ptr).view().pagetable;
            let va_range = spec_va_range_2m(va, len);
            &&& final(krnl).pt_mp.dom().contains(pt_ptr)
            &&& forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pt_ptr).mapping_2m().dom().contains(va_range.view().spec_index(j))
        },
{
    let ghost entry_u = kernel_k_to_kernel_u(*krnl);
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if len == 0 || len > usize::MAX / 0x200000usize || !va_2m_valid(va) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return (RetValueType::Error, Ghost(entry_u));
    }
    let span = len * 0x200000usize;
    if va >= usize::MAX - span || !va_2m_range_valid(va, len) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return (RetValueType::Error, Ghost(entry_u));
    }
    let locked = match unmap_4k_lock_current_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Ok(e) => e,
        Err(r) => {
            proof { unmap_2m_lock_rejected_result_from_k(&*old(krnl), cpu_id, va, len, r); }
            return (r, Ghost(entry_u));
        },
    };
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(thread_perm) = locked.thread_lock_perm;
    let ret = unmap_2m_lock_pagetable_and_unmap(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, locked.process_ptr, locked.thread_ptr, Ghost(*old(lctx)), Tracked(cpu_perm),
        Tracked(thread_perm));
    (ret, Ghost(entry_u))
}
}
