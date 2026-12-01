//! Whole-kernel carry across isolated production payload writes and process unlocks.

use veriflat_kernel_core::*;
use veriflat_alloc_page::merge_2m::{merge_2m_metadata::{merge_2m_head, merge_2m_tail}, merge_2m_thread_quotas::merge_2m_exchange_thread_quotas};
use veriflat_alloc_page::split_2m::{split_2m_metadata::{split_2m_head, split_2m_tail}, split_2m_thread_quotas::split_2m_exchange_thread_quotas};
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn endpoint_enqueue_waiter_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, thread: RwLockThreadPtr, waiting_state: ThreadState, node_addr: usize, node: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.dom().contains(key),
        old(krnl).ep_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(krnl).ep_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ep_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ep_mp.spec_index(key).view().inv(),
        waiting_state.is_endpoint_waiting(),
        node.view().is_init(),
        node.view().addr() == node_addr,
        node.view().value().view() == thread,
        !old(krnl).ep_mp.spec_index(key).view().queue.view().contains(thread),
        old(krnl).ep_mp.spec_index(key).view().queue.length != usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ep_mp.borrow_mut_typed(key, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), lock_perm);
    value.enqueue_waiter(thread, waiting_state, node_addr, node);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn merge_2m_tail_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PageIndex,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node: Tracked<PointsTo<Node<PagePtr>>>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        index_valid(NUM_PAGES, key),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Free4k,
        node.view().is_init(),
        node.view().addr() == old(krnl).pg_arr.spec_index(key).view().view().free_list_node_storage.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = merge_2m_tail(value, node);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn split_2m_tail_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PageIndex,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, allocator: RwLockPageAllocatorPtr, owner: RwLockContainerPtr, perm: Tracked<PagePerm4k>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        index_valid(NUM_PAGES, key),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Merged2m,
        perm.view().is_init(),
        perm.view().addr() == old(krnl).pg_arr.spec_index(key).view().view().addr,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = split_2m_tail(value, allocator, owner, perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn merge_2m_head_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PageIndex,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, Ghost(source): Ghost<PageLockedArray>, Ghost(allocator): Ghost<RwLockPageAllocatorPtr>, tail: Tracked<Map<usize, PagePerm4k>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        index_valid(NUM_PAGES, key),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Free4k,
        page_index_2m_valid(key),
        page_array_wf(source),
        old(krnl).pg_arr.spec_index(key).view().view() == source.spec_index(key).view().view(),
        old(krnl).pg_arr.spec_index(key).view().view().addr == key * PAGE_SZ_4K,
        tail.view().dom() == Set::<usize>::range(1, 512),
        forall|i: usize| #![trigger tail.view().spec_index(i)] 1 <= i < 512 ==> {
            &&& source.spec_index((key + i) as usize).view().view().state is Free4k
            &&& source.spec_index((key + i) as usize).view().view().perm_4k.view() == Some(tail.view().spec_index(i))
            &&& tail.view().spec_index(i).is_init()
            &&& tail.view().spec_index(i).addr() == (key + i) * PAGE_SZ_4K
        },
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    merge_2m_head(value, Ghost(key), Ghost(allocator), Ghost(source), tail);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn split_2m_head_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PageIndex,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, Ghost(source): Ghost<PageLockedArray>, Ghost(allocator): Ghost<RwLockPageAllocatorPtr>,
) -> (ret: Tracked<Map<usize, PagePerm4k>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        index_valid(NUM_PAGES, key),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Free2m,
        page_index_2m_valid(key),
        page_array_wf(source),
        old(krnl).pg_arr.spec_index(key).view().view() == source.spec_index(key).view().view(),
        old(krnl).pg_arr.spec_index(key).view().view().addr == key * PAGE_SZ_4K,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = split_2m_head(value, Ghost(key), Ghost(allocator), Ghost(source));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn merge_2m_exchange_thread_quotas_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(key).view().quota_4k >= 512,
        old(krnl).thrd_mp.spec_index(key).view().quota_2m < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    merge_2m_exchange_thread_quotas(value);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn split_2m_exchange_thread_quotas_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(key).view().quota_2m > 0,
        old(krnl).thrd_mp.spec_index(key).view().quota_4k <= usize::MAX - 512,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    split_2m_exchange_thread_quotas(value);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn process_map_wunlock_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).prc_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).prc_mp.lock_id_by_key(key), KernelObjId::Process(key)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.prc_mp.wunlock(key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Process(key)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

} // verus!
