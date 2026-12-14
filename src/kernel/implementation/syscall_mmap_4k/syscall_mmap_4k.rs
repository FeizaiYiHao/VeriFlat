use vstd::prelude::*;

use crate::*;

use super::syscall_mmap_4k_lock_helpers::mmap_4k_attempt;
use super::syscall_mmap_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_mmap_4k_trace::mmap_4k_syscall_ensures_from_k;

verus! {
    /// Map writable, executable anonymous 4K pages into the running process.
    /// The call write-locks the cpu and thread once and first enters to read: it read-locks the pagetable and holds the
    /// range's 2M windows. When one of those windows has no L2 page yet, it releases only the pagetable, records the hold
    /// step with the cpu and thread still write-locked, and enters again to fill: the pagetable is write-locked while the
    /// missing L4 and L3 directories are installed and then downgraded to a read lock. Success records the entering step
    /// (after the hold step when filling), one step per installed directory page, downgrade, or published leaf, and an
    /// exiting step. Failure records no step, or the hold step and a release step when the fill section rejected the range.
    /// The result uses the entry state for an empty trace, the read step's entry state when reading, or the fill
    /// section's start, which other cpus may have changed since the hold step.
    pub fn syscall_mmap_4k(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, len: usize) -> (ret: RetValueType)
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
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            mmap_4k_syscall_ensures(kernel_k_to_kernel_u(*old(krnl)), final(krnl), final(steps).view(), cpu_id, va, len, ret),
    {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
        if len == 0 || len > usize::MAX / 4096usize || !va_4k_valid(va) {
            proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx); }
            return RetValueType::Error;
        }
        let span = len * 4096usize;
        if va >= usize::MAX - span || !va_4k_range_valid(va, len) {
            proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx); }
            return RetValueType::Error;
        }
        let va_range = VaRange4k::new(va, len);
        let (result, Ghost(start_u)) = mmap_4k_attempt(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, &va_range);
        proof { mmap_4k_syscall_ensures_from_k(kernel_k_to_kernel_u(*old(krnl)), &*krnl, steps.view(), start_u, cpu_id, va, len, result); }
        result
    }
} // verus!
