//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn thrd_mp_fresh_to_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    frame: Tracked<PointsTo<Registers>>, initial_regs: &Registers,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>, usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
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
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
        index_valid(NUM_CPUS, cpu_id),
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.fresh_to_scheduled(key, cpu_id, frame, initial_regs);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_consume_staged_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, pg_ptr: PagePtr,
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
        old(krnl).thrd_mp.spec_index(key).view().temp_alloc_cache_4k.view().contains(pg_ptr),
        old(krnl).thrd_mp.spec_index(key).view().quota_4k >= 1,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.consume_staged_4k(pg_ptr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_accept_queued_caller_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, caller_ptr: RwLockThreadPtr,
    caller_depth: Ghost<nat>,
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
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        old(krnl).thrd_mp.spec_index(key).view().caller is None,
        old(krnl).thrd_mp.spec_index(key).view().callee is None,
        caller_ptr != key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.accept_queued_caller(caller_ptr, key, caller_depth);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_add_owned_thread_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockProcessPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, payload_thread: RwLockThreadPtr,
    node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().inv(),
        old(krnl).prc_mp.spec_index(key).view().state.view() is Creating || old(krnl).prc_mp.spec_index(key).view().state.view() is Running,
        node_perm.is_init(),
        node_perm.addr() == node_addr,
        !old(krnl).prc_mp.spec_index(key).view().owned_threads.view().contains(payload_thread),
        old(krnl).prc_mp.spec_index(key).view().owned_threads.view().len() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    value.add_owned_thread(payload_thread, node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_remove_exiting_thread_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockProcessPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, node_addr: usize,
    quota_4k: usize, quota_2m: usize,
    quota_1g: usize,
) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().inv(),
        old(krnl).prc_mp.spec_index(key).view().owned_threads.dom().contains(node_addr),
        old(krnl).prc_mp.spec_index(key).view().quota_4k + quota_4k <= usize::MAX,
        old(krnl).prc_mp.spec_index(key).view().quota_2m + quota_2m <= usize::MAX,
        old(krnl).prc_mp.spec_index(key).view().quota_1g + quota_1g <= usize::MAX,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.view().len() == 1 ==> old(krnl).prc_mp.spec_index(key).view().quota_4k + quota_4k == 0 && old(krnl).prc_mp.spec_index(key).view().quota_2m + quota_2m == 0 && old(krnl).prc_mp.spec_index(key).view().quota_1g + quota_1g == 0,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.view().len() == 1 ==> old(krnl).prc_mp.spec_index(key).view().state.view() is TablesEmptied,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.view().len() != 1 ==> old(krnl).prc_mp.spec_index(key).view().state.view() is Running,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.remove_exiting_thread(node_addr, quota_4k, quota_2m, quota_1g);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_remove_killed_thread_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockProcessPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, node_addr: usize,
    quota_4k: usize, quota_2m: usize,
    quota_1g: usize,
) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().inv(),
        old(krnl).prc_mp.spec_index(key).view().state.view() is Killing,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.dom().contains(node_addr),
        old(krnl).prc_mp.spec_index(key).view().quota_4k + quota_4k <= usize::MAX,
        old(krnl).prc_mp.spec_index(key).view().quota_2m + quota_2m <= usize::MAX,
        old(krnl).prc_mp.spec_index(key).view().quota_1g + quota_1g <= usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.remove_killed_thread(node_addr, quota_4k, quota_2m, quota_1g);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_remove_shared_4k_mapping_writeback_carries_holdings(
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
        old(krnl).pg_arr.spec_index(key).view().view().mappings().contains((pagetable_ptr, va)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count > 1,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    remove_shared_4k_mapping(value, pagetable_ptr, va);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pg_arr_remove_last_4k_mapping_to_cache_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, pagetable_ptr: RwLockPageTableRoot,
    va: VAddr, allc_ptr: RwLockPageAllocatorPtr,
    cpu_id: CpuId,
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
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped4k,
        old(krnl).pg_arr.spec_index(key).view().view().mappings().contains((pagetable_ptr, va)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = remove_last_4k_mapping_to_cache(value, pagetable_ptr, va, allc_ptr, cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_remove_shared_4k_iommu_mapping_writeback_carries_holdings(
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
        old(krnl).pg_arr.spec_index(key).view().view().iommu_mappings().contains((iommu_table_ptr, iova)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count > 1,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    remove_shared_4k_iommu_mapping(value, iommu_table_ptr, iova);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pg_arr_remove_last_4k_iommu_mapping_to_cache_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, iommu_table_ptr: RwLockPageTableRoot,
    iova: VAddr, allc_ptr: RwLockPageAllocatorPtr,
    cpu_id: CpuId,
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
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped4k,
        old(krnl).pg_arr.spec_index(key).view().view().iommu_mappings().contains((iommu_table_ptr, iova)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = remove_last_4k_iommu_mapping_to_cache(value, iommu_table_ptr, iova, allc_ptr, cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pg_arr_remove_shared_2m_mapping_writeback_carries_holdings(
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
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped2m,
        old(krnl).pg_arr.spec_index(key).view().view().mappings().contains((pagetable_ptr, va)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count > 1,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    remove_shared_2m_mapping(value, pagetable_ptr, va);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pg_arr_remove_last_2m_mapping_to_cache_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: PageIndex, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, pagetable_ptr: RwLockPageTableRoot,
    va: VAddr, allc_ptr: RwLockPageAllocatorPtr,
    cpu_id: CpuId,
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
        old(krnl).pg_arr.spec_index(key).view().view().state is Mapped2m,
        old(krnl).pg_arr.spec_index(key).view().view().mappings().contains((pagetable_ptr, va)),
        old(krnl).pg_arr.spec_index(key).view().view().ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.pg_arr.borrow_mut_typed(key, Ghost(lctx.page_lock_map()), Tracked(lctx), lock_perm);
    let ret = remove_last_2m_mapping_to_cache(value, pagetable_ptr, va, allc_ptr, cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

}
