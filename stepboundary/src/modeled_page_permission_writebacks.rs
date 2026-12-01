//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn pg_arr_take_perm_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Ghost(held): Ghost<Map<PageIndex, TypedHeldLock>>, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(held, lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(held, key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().perm_4k.view().is_some(),
        old(krnl).pg_arr.spec_index(key).view().view().perm_inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Free4k || old(krnl).pg_arr.spec_index(key).view().view().state is Owned4k,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        !final(krnl).pg_arr.spec_index(key).view().view().perm_inv(),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(held), Tracked(lctx), lock_perm);
    let ret = take_perm_4k(value);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_take_perm_2m_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Ghost(held): Ghost<Map<PageIndex, TypedHeldLock>>, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm2m>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(held, lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(held, key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().perm_2m.view().is_some(),
        old(krnl).pg_arr.spec_index(key).view().view().perm_inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Free2m || old(krnl).pg_arr.spec_index(key).view().view().state is Owned2m,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        !final(krnl).pg_arr.spec_index(key).view().view().perm_inv(),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(held), Tracked(lctx), lock_perm);
    let ret = take_perm_2m(value);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

}
