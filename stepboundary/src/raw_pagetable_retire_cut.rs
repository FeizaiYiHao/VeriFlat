//! The actual lower-map removal after its whole-root entry has been unpublished.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The actual whole-root map removal before retirement takes the tracked lower half.
pub fn retired_root_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<PageTableBigLocked, (), (), PAGE_TABLE_HAS_KILL_STATE, PerCpuReaderSlots>>)
    requires
        old(krnl).pt_mp.dom().contains(key),
        old(krnl).pt_mp.spec_index(key).wlocked_by(lctx),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.pt_mp.remove_with_perm(key, Tracked(lctx));
    proof {
        assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
            reveal(other_threads_holdings_kept);
            assert(table_roots_kept(section_start, *krnl, lctx.thread_id())) by {
                broadcast use vstd::set::lemma_set_remove_same, vstd::set::lemma_set_remove_different;
            };
            assert(table_owners_and_windows_kept(section_start, *krnl, lctx.thread_id())) by {
                broadcast use pagetable_window_holders_hold_pagetable_at;
            };
        };
    }
    ret
}

/// Removes the now-unpublished table's tracked lower half at the actual retire cut.
/// The retirement caller supplies lower-map well-formedness on entry. The actual
/// preceding LockedMap removal drops only key, giving the domain facts below.
pub proof fn retired_table_lower_remove_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, key: RwLockPageTableRoot, tracked lctx: &LocalContext,
) -> (tracked lower: PageTableLower)
    requires
        old(krnl).pt_lower.view().dom().contains(key),
        !old(krnl).pt_mp.dom().contains(key),
        old(krnl).pt_mp.dom().subset_of(old(krnl).pt_lower.view().dom()),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_remove(key);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(table_owners_and_windows_kept(section_start, *krnl, lctx.thread_id())) by {
            broadcast use vstd::map::axiom_map_remove_different;
        };
    };
    lower
}

}
