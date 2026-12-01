//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn thrd_mp_add_free_quota_pending_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_4k_at_depth(depth),
        *old(counter) < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.add_free_quota_pending_4k(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_clear_free_quota_pending_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_4k_at_depth(depth),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.clear_free_quota_pending_4k(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_refund_direct_free_quota_pending_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        !(old(krnl).thrd_mp.spec_index(key).view().state is DANGLING),
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().direct_free_quota_pending_4k.view(),
        old(krnl).thrd_mp.spec_index(key).view().quota_4k + *old(counter) <= usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.refund_direct_free_quota_pending_4k(counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_add_free_quota_pending_2m_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_2m_at_depth(depth),
        *old(counter) < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.add_free_quota_pending_2m(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_clear_free_quota_pending_2m_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_2m_at_depth(depth),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.clear_free_quota_pending_2m(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_refund_direct_free_quota_pending_2m_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        !(old(krnl).thrd_mp.spec_index(key).view().state is DANGLING),
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().direct_free_quota_pending_2m.view(),
        old(krnl).thrd_mp.spec_index(key).view().quota_2m + *old(counter) <= usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.refund_direct_free_quota_pending_2m(counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_add_free_quota_pending_1g_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_1g_at_depth(depth),
        *old(counter) < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.add_free_quota_pending_1g(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_clear_free_quota_pending_1g_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, depth: usize,
    counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        depth <= old(krnl).thrd_mp.spec_index(key).view().container_depth,
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().free_quota_pending_1g_at_depth(depth),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.clear_free_quota_pending_1g(depth, counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_refund_direct_free_quota_pending_1g_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, counter: &mut usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        !(old(krnl).thrd_mp.spec_index(key).view().state is DANGLING),
        *old(counter) == old(krnl).thrd_mp.spec_index(key).view().direct_free_quota_pending_1g.view(),
        old(krnl).thrd_mp.spec_index(key).view().quota_1g + *old(counter) <= usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.refund_direct_free_quota_pending_1g(counter);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
