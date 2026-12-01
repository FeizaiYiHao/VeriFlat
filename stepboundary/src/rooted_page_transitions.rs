//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn page_array_move_free_4k_to_global_list_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pg_idx: PageIndex, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&LocalContext>, Tracked(page_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        page_array_wf(old(krnl).pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(pg_idx).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PreCpuCache { cpu_id } }),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    page_array_move_free_4k_to_global_list(&mut krnl.pg_arr, pg_idx, allc_ptr, cpu_id, Tracked(lctx), Tracked(page_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn page_array_move_free_4k_to_cpu_cache_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pg_idx: PageIndex, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&LocalContext>, Tracked(page_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        page_array_wf(old(krnl).pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(pg_idx).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList }),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    page_array_move_free_4k_to_cpu_cache(&mut krnl.pg_arr, pg_idx, allc_ptr, cpu_id, Tracked(lctx), Tracked(page_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn page_array_retype_owned_4k_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pg_idx: PageIndex, new_state: PageState, Tracked(lctx): Tracked<&LocalContext>, Tracked(page_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        page_array_wf(old(krnl).pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(pg_idx).view().view().state is Owned4k,
        new_state is Allocated4k,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = page_array_retype_owned_4k(&mut krnl.pg_arr, pg_idx, new_state, Ghost(lctx.page_lock_map()), Tracked(lctx), Tracked(page_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn page_array_retype_owned_4k_for_container_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, child_ctn_ptr: RwLockContainerPtr, pg_ptr: PagePtr, page_state: Allocated4KPageState, Tracked(lctx): Tracked<&LocalContext>, Tracked(page_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        page_array_wf(old(krnl).pg_arr),
        page_ptr_valid(pg_ptr),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Owned4k,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = page_array_retype_owned_4k_for_container(&mut krnl.pg_arr, child_ctn_ptr, pg_ptr, page_state, Ghost(lctx.page_lock_map()), Tracked(lctx), Tracked(page_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn page_array_retype_owned_2m_for_container_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, child_ctn_ptr: RwLockContainerPtr, pg_ptr: PagePtr, page_state: Allocated2MPageState, Tracked(lctx): Tracked<&LocalContext>, Tracked(page_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm2m>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        page_array_wf(old(krnl).pg_arr),
        page_ptr_2m_valid(pg_ptr),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Owned2m,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = page_array_retype_owned_2m_for_container(&mut krnl.pg_arr, child_ctn_ptr, pg_ptr, page_state, Ghost(lctx.page_lock_map()), Tracked(lctx), Tracked(page_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn page_free_list_node_take_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: PageIndex, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PageIndex>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= index < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).pg_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(index).view().view().free_list_node_storage.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(index, Ghost(lctx.page_lock_map()), Tracked(lctx), lp);
    let ret = value.free_list_node_storage.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn page_free_list_node_put_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: PageIndex, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>, node_perm: Tracked<PointsTo<Node<PageIndex>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= index < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).pg_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        !old(krnl).pg_arr.spec_index(index).view().view().free_list_node_storage.is_init(),
        old(krnl).pg_arr.spec_index(index).view().view().free_list_node_storage.addr() == node_perm.view().addr(),
        node_perm.view().is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(index, Ghost(lctx.page_lock_map()), Tracked(lctx), lp);
    value.free_list_node_storage.put(node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
