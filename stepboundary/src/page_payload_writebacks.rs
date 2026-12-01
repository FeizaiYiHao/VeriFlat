//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn pg_arr_set_4k_staging_next_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, next: PagePtr,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Owned4k || old(krnl).pg_arr.spec_index(key).view().view().state is Free4k,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    set_4k_staging_next(value, next);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pg_arr_convert_owned_4k_to_free_global_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, allc_ptr: RwLockPageAllocatorPtr,
    owning_container: RwLockContainerPtr,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Owned4k,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = convert_owned_4k_to_free_global(value, allc_ptr, owning_container);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_retype_owned_4k_to_kernel_object_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, new_state: PageState,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Owned4k,
        new_state is Allocated4k,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = retype_owned_4k_to_kernel_object(value, new_state);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_convert_kernel_object_4k_to_free_cache_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, Tracked(perm): Tracked<PagePerm4k>,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Allocated4k,
        perm.is_init(),
        perm.addr() == old(krnl).pg_arr.spec_index(key).view().view().addr,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = convert_kernel_object_4k_to_free_cache(value, Tracked(perm), allc_ptr, cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_convert_kernel_object_2m_to_free_global_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, Tracked(perm): Tracked<PagePerm2m>,
    allc_ptr: RwLockPageAllocatorPtr, owning_container: RwLockContainerPtr,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Allocated2m,
        perm.is_init(),
        perm.addr() == old(krnl).pg_arr.spec_index(key).view().view().addr,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = convert_kernel_object_2m_to_free_global(value, Tracked(perm), allc_ptr, owning_container);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_convert_kernel_object_4k_to_free_global_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, Tracked(perm): Tracked<PagePerm4k>,
    allc_ptr: RwLockPageAllocatorPtr, owning_container: RwLockContainerPtr,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Allocated4k,
        perm.is_init(),
        perm.addr() == old(krnl).pg_arr.spec_index(key).view().view().addr,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = convert_kernel_object_4k_to_free_global(value, Tracked(perm), allc_ptr, owning_container);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_add_4k_mapping_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, pagetable_ptr: RwLockPageTableRoot,
    va: VAddr,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped4k,
        va_4k_valid(va),
        !old(krnl).pg_arr.spec_index(key).view().view().mappings().contains((pagetable_ptr, va)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    add_4k_mapping(value, pagetable_ptr, va);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pg_arr_add_4k_iommu_mapping_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, iommu_table_ptr: RwLockPageTableRoot,
    iova: VAddr,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pg_arr.inv(),
        0 <= key < NUM_PAGES,
        old(krnl).pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id()),
        old(krnl).pg_arr.spec_index(key).view().is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.page_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).pg_arr.spec_index(key).view().locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(key).view().view().inv(),
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped4k,
        iova_4k_valid(iova),
        !old(krnl).pg_arr.spec_index(key).view().view().iommu_mappings().contains((iommu_table_ptr, iova)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    add_4k_iommu_mapping(value, iommu_table_ptr, iova);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
