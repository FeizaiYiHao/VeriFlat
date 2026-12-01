//! Actual retirement of an actor-owned whole root and its tracked lower half.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// Inherits lower-map well-formedness from kill_retire_remove_tables.
pub fn remove_pagetable_and_reclaim_4k_page_perms_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pagetable_ptr: RwLockPageTableRoot,
    Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: (Tracked<PagePerm4k>, Tracked<PagePerm4k>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.spec_index(pagetable_ptr).is_init(),
        old(krnl).pt_lower.view().dom().contains(pagetable_ptr),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).wf(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).page_closure() =~= set![old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.cr3],
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        old(lctx).kernel_view_locking_state() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.remove_pagetable_and_reclaim_4k_page_perms(pagetable_ptr, Tracked(lock_perm), Tracked(lctx));
    proof {
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            assert(table_roots_kept(section_start, *krnl, old(lctx).thread_id())) by {
                broadcast use vstd::map::axiom_map_remove_different;
            };
            assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
                broadcast use vstd::map::axiom_map_remove_different;
            };
        };
    }
    ret
}

}
