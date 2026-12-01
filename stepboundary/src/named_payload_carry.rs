//! Actor-owned payload edits inside an already-framed section.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn allc_4k_mp_push_cache_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize, node_perm: Tracked<PointsTo<Node<PagePtr>>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_cache_4k_lock_map(), (alloc_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        node_perm.view().is_init(),
        !old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().contains(node_perm.view().value().view()),
        node_perm.view().addr() == node_addr,
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).total_free_pages.view() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_4k_mp.push_cache_page_typed(alloc_ptr, cpu_id, node_addr, node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_pop_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_4k_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.view().len() > 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_4k_mp.pop_global_pool_page_typed(alloc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_pop_cache_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_cache_2m_lock_map(), (alloc_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_2m_mp.pop_cache_page_typed(alloc_ptr, cpu_id, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_push_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, node_addr: usize, node_perm: Tracked<PointsTo<Node<PagePtr>>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_2m_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.view().view().contains(node_perm.view().value().view()),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).total_free_pages.view() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_2m_mp.push_global_pool_page_typed(alloc_ptr, node_addr, node_perm, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_1g_mp_pop_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id()),
        old(krnl).allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id()),
        old(krnl).allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_1g_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.view().len() > 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_1g_mp.pop_global_pool_page_typed(alloc_ptr, Ghost(lctx.allocator_quota_1g_lock_map()), Ghost(lctx.allocator_cache_1g_lock_map()), Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_1g_mp_push_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, node_addr: usize, node_perm: Tracked<PointsTo<Node<PagePtr>>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id()),
        old(krnl).allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id()),
        old(krnl).allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_1g_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.view().view().contains(node_perm.view().value().view()),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).total_free_pages.view() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_1g_mp.push_global_pool_page_typed(alloc_ptr, node_addr, node_perm, Ghost(lctx.allocator_quota_1g_lock_map()), Ghost(lctx.allocator_cache_1g_lock_map()), Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn page_borrow_free_1g_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: PageIndex, dst: RwLockContainerPtr, dst_allocator: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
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
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let page = krnl.pg_arr.borrow_mut_typed(index, Ghost(lctx.page_lock_map()), Tracked(lctx), lp);
    page.state = PageState::Free1g { allocator_ptr: Ghost(dst_allocator), state: FreePageAllocatorState::GlobalList };
    page.owning_container = dst;
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}


/// Replays the actual write-held IOMMU table borrow and 4K unmap.
pub fn iommu_unmap_4k_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, iommu_table_ptr: RwLockPageTableRoot,
    indices: (L4Index, L3Index, L2Index, L1Index), target_l1_ptr: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(spec_index2va(indices)),
        !old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().spec_index(spec_index2va(indices)).present || old(krnl).it_mp.spec_index(iommu_table_ptr).view().did is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    assert(krnl.it_mp.perms_wf() && krnl.it_mp.spec_index(iommu_table_ptr).inv()) by {
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        iommu_table_perms_wf_at(krnl.it_mp, iommu_table_ptr);
    };
    let iommu_table = krnl.it_mp.borrow_mut_typed(iommu_table_ptr, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(iommu_table_lock_perm));
    iommu_table.unmap_4k_page_kernel(indices.0, indices.1, indices.2, indices.3, target_l1_ptr, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

}
