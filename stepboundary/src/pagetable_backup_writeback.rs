//! The exclusive-root ghost backup assignment, separated from the higher/lower mutation.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The exclusive root excludes peer payload holders and window views use the live lower map.
pub fn refresh_actor_pagetable_lower_backup(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_lower.view().dom().contains(root),
        old(krnl).pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        old(krnl).pt_mp.spec_index(root).is_init(),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        final(krnl).pt_mp.spec_index(root).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(root),
{
    let tracked lower = krnl.pt_lower.borrow().tracked_borrow(root);
    let pagetable = krnl.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(lctx), lock_perm);
    proof { pagetable.lower_backup = Ghost(*lower); }
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        pagetable_lock_op_implies_pagetable_invariant_fields_unchanged(old(krnl).pt_mp, krnl.pt_mp, krnl.pt_lower.view(), root);
        reveal(other_threads_holdings_kept);
    };
}

/// A write-held root can restore its previous backup while carrying the completed writeback's peer holdings.
pub fn restore_actor_pagetable_lower_backup_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    Ghost(previous): Ghost<PageTableLower>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        old(krnl).pt_mp.spec_index(root).is_init(),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        *final(krnl) == (KernelK { pt_mp: final(krnl).pt_mp, ..*old(krnl) }),
        final(krnl).pt_mp.unchanged_except(&old(krnl).pt_mp, root),
        final(krnl).pt_mp.spec_index(root).view() == (PageTableBigLocked { lower_backup: Ghost(previous), ..old(krnl).pt_mp.spec_index(root).view() }),
        final(krnl).pt_mp.spec_index(root).locking_thread() == old(krnl).pt_mp.spec_index(root).locking_thread(),
        final(krnl).pt_mp.lock_id_by_key(root) == old(krnl).pt_mp.lock_id_by_key(root),
{
    let pagetable = krnl.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(lctx), lock_perm);
    proof { pagetable.lower_backup = Ghost(previous); }
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        pagetable_lock_op_implies_pagetable_invariant_fields_unchanged(old(krnl).pt_mp, krnl.pt_mp, krnl.pt_lower.view(), root);
        reveal(other_threads_holdings_kept);
    };
}

/// The final relation certifies the original cut only when this is the isolated writeback.
pub fn refresh_actor_pagetable_lower_backup_reflects_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_lower.view().dom().contains(root),
        old(krnl).pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        old(krnl).pt_mp.spec_index(root).is_init(),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id())
            ==> other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
{
    let tracked lower = krnl.pt_lower.borrow().tracked_borrow(root);
    let pagetable = krnl.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(lctx), lock_perm);
    proof { pagetable.lower_backup = Ghost(*lower); }
    proof {
        let actor = lctx.thread_id();
        if other_threads_holdings_kept(section_start, *krnl, actor) {
            assert(other_threads_holdings_kept(section_start, *old(krnl), actor)) by {
                pagetable_lock_op_implies_pagetable_invariant_fields_unchanged(old(krnl).pt_mp, krnl.pt_mp, krnl.pt_lower.view(), root);
                reveal(other_threads_holdings_kept);
            };
        }
    }
}

} // verus!
