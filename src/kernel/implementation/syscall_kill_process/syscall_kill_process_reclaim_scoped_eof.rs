use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_reclaim_scoped_spec::{kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing, kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing,
    kill_retire_table_page_scoped_eof_transition_framing};

verus! {
/// Every page-owner relation holds after the last mapping of `pg_ptr`, a non-empty leaf of `pagetable`, leaves with its
/// record and the page returns to its owner's 4K allocator.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_owners(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
}

/// Every page keeps the mapping records of the page tables after the last mapping of `pg_ptr` leaves `pagetable` and
/// the page returns to its owner's 4K allocator.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_4k(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_2m(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_1g(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
}

/// `kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings` for the 4K mappings.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_4k(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    assert(mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { broadcast use spec_va_4k_valid_index_roundtrip,
        spec_va_4k_index_roundtrip_at; reveal(mapped_4k_page_pagetable_wf); reveal(pagetable_lower_wf); };
}

/// `kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings` for the 2M mappings.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_2m(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    assert(mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { broadcast use spec_va_2m_valid_index_roundtrip; reveal(mapped_2m_page_pagetable_wf); reveal(pagetable_lower_wf); };
}

/// `kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings` for the 1G mappings.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings_1g(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    assert(mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(mapped_1g_page_pagetable_wf); reveal(pagetable_lower_wf); };
}

/// The mapping relations and the allocator invariants hold after the last mapping of `pg_ptr` leaves `pagetable` and
/// the page returns to its owner's 4K allocator.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_page_relations(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); reveal(page_array_wf); };
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        let proc_ptr = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
        reveal(container_process_page_pagetable_wf); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, proc_ptr); reveal(container_kill_retire_wf); reveal(container_allocator_wf);
    };
    assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_global_pool_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf); reveal(page_array_wf);
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements; broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().insert_ensures(0, pg_ptr);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
}

/// The page that returns to its owner's 4K allocator carries one unit of quota, which that allocator's quota gains.
proof fn kill_reclaim_nonempty_4k_page_scoped_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        pre.allc_4k_mp.dom().contains(allc_ptr),
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf); };
}

pub(crate) proof fn kill_reclaim_nonempty_4k_page_scoped_eof(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_4k_valid(va)
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va)) is Some
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.addr == pg_ptr
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(spec_v2l4index(va)) is None
            &&& pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va))->0.perm.is_io
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().inv(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
{
    reveal(kill_reclaim_nonempty_4k_page_scoped_eof_transition_framing);
    assert(post.subsystems_inv()) by { reveal(page_array_wf); reveal(allocator_objects_wf); reveal(pagetable_table_stale_cpus_only_when_wlocked); };
    kill_reclaim_nonempty_4k_page_scoped_eof_page_owners(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_nonempty_4k_page_scoped_eof_page_mappings(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_nonempty_4k_page_scoped_eof_page_relations(pre, post, pagetable, va, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_nonempty_4k_page_scoped_eof_allocator_quota_wf(pre, post, pagetable, va, pg_ptr, allc_ptr, cpu_id, node_addr);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); broadcast use spec_va_4k_valid_index_roundtrip; };
    assert(post.memory_management_inv()) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable);
        reveal(cpu_tlb_wf); reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
    };
    structure_caches_dirty_maps_and_table_structures_unchanged_implies_cpu_structure_cache_wf(pre, post);
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by {
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
        kernel_cpu_nonlock_fields_unchanged_for_equal(pre.cpu_arr, post.cpu_arr);
        kernel_process_nonlock_fields_unchanged_for_equal(pre.prc_mp, post.prc_mp);
    };
    kernel_endpoint_nonlock_fields_unchanged_for_equal(pre.edp_mp, post.edp_mp);
}

/// Every page-owner relation holds after the last mapping of `pg_ptr` leaves the IOMMU table `iommu_table` and the
/// page returns to its owner's 4K allocator.
proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_owners(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        ({
            let iova = spec_index2va(indices);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.it_mp.dom().contains(iommu_table)
            &&& pei_valid(indices.0)
            &&& pei_valid(indices.1)
            &&& pei_valid(indices.2)
            &&& pei_valid(indices.3)
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova)
            &&& !pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).present
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).addr == pg_ptr
            &&& pre.it_mp.spec_index(iommu_table).locking_thread() is Write
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
{
    reveal(kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
}

/// The mapping relations and the allocator invariants hold after the last mapping of `pg_ptr` leaves the IOMMU table
/// `iommu_table` and the page returns to its owner's 4K allocator.
proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        ({
            let iova = spec_index2va(indices);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.it_mp.dom().contains(iommu_table)
            &&& pei_valid(indices.0)
            &&& pei_valid(indices.1)
            &&& pei_valid(indices.2)
            &&& pei_valid(indices.3)
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova)
            &&& !pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).present
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).addr == pg_ptr
            &&& pre.it_mp.spec_index(iommu_table).locking_thread() is Write
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations_mappings(pre, post, iommu_table, indices, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations_allocators(pre, post, iommu_table, indices, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
}

/// `kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations` for the page-mapping and table relations.
proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations_mappings(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        ({
            let iova = spec_index2va(indices);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.it_mp.dom().contains(iommu_table)
            &&& pei_valid(indices.0)
            &&& pei_valid(indices.1)
            &&& pei_valid(indices.2)
            &&& pei_valid(indices.3)
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova)
            &&& !pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).present
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).addr == pg_ptr
            &&& pre.it_mp.spec_index(iommu_table).locking_thread() is Write
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
{
    reveal(kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(pre.pg_arr.spec_index(pg_idx).view().view().iommu_mappings().contains((iommu_table, spec_index2va(indices))) && pre.pg_arr.spec_index(pg_idx).view().view().mappings().len() == 0) by {
        reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); page_array_wf_at(pre.pg_arr, pg_idx); page_ptr_roundtrip();
    };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); reveal(page_array_wf); };
    assert(mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(mapped_4k_page_pagetable_wf); reveal(pagetable_lower_wf); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); reveal(pagetable_lower_wf);
    };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by {
        container_process_page_pagetable_wf_preserved_for_page_mapping_fields_eq(post.ctn_mp, post.prc_mp, post.pt_mp, pre.pg_arr, post.pg_arr);
        reveal(mapped_4k_page_pagetable_wf);
        reveal(mapped_2m_page_pagetable_wf);
    };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
}

/// `kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations` for the allocator relations.
proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations_allocators(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        ({
            let iova = spec_index2va(indices);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.it_mp.dom().contains(iommu_table)
            &&& pei_valid(indices.0)
            &&& pei_valid(indices.1)
            &&& pei_valid(indices.2)
            &&& pei_valid(indices.3)
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova)
            &&& !pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).present
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).addr == pg_ptr
            &&& pre.it_mp.spec_index(iommu_table).locking_thread() is Write
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        post.subsystems_inv(),
    ensures
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(pre.pg_arr.spec_index(pg_idx).view().view().iommu_mappings().contains((iommu_table, spec_index2va(indices))) && pre.pg_arr.spec_index(pg_idx).view().view().mappings().len() == 0) by {
        reveal(page_mappings_iommu_table_wf); page_array_wf_at(pre.pg_arr, pg_idx); page_ptr_roundtrip();
    };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        let proc_ptr = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
        assert(pre.pg_arr.spec_index(pg_idx).view().view().iommu_mappings().contains((iommu_table, spec_index2va(indices)))) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); };
        reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, proc_ptr); reveal(container_kill_retire_wf); reveal(container_allocator_wf);
    };
    assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_global_pool_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf); reveal(page_array_wf);
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements; broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().insert_ensures(0, pg_ptr);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
}

/// The page that returns to its owner's 4K allocator carries one unit of quota, which that allocator's quota gains.
proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr,
    cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.allc_4k_mp.dom().contains(allc_ptr),
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf); };
}

/// Every invariant holds after the last mapping of `pg_ptr`, a hidden leaf of the IOMMU table `iommu_table`, is removed
/// and the page returns to shard `cpu_id` of its owner's 4K allocator `allc_ptr`, whose quota grows by one.
pub(crate) proof fn kill_reclaim_unmapped_iommu_4k_page_scoped_eof(
    pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), pg_ptr: PagePtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr),
        ({
            let iova = spec_index2va(indices);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.it_mp.dom().contains(iommu_table)
            &&& pei_valid(indices.0)
            &&& pei_valid(indices.1)
            &&& pei_valid(indices.2)
            &&& pei_valid(indices.3)
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova)
            &&& !pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).present
            &&& pre.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(iova).addr == pg_ptr
            &&& pre.it_mp.spec_index(iommu_table).locking_thread() is Write
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped4k
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& pre.allc_4k_mp.dom().contains(allc_ptr)
            &&& !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr
        }),
        iommu_table_objects_wf(post.it_mp),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().inv(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
        iommu_table_tlb_entries_present(pre.iommu_tlb, pre.irt.view(), pre.it_mp, iommu_table),
    ensures
        post.inv(),
        iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, iommu_table),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
{
    reveal(kill_reclaim_unmapped_iommu_4k_page_scoped_eof_transition_framing);
    assert(post.subsystems_inv()) by { reveal(pagetable_objects_wf); reveal(page_array_wf); reveal(allocator_objects_wf); };
    kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_owners(pre, post, iommu_table, indices, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_unmapped_iommu_4k_page_scoped_eof_page_relations(pre, post, iommu_table, indices, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_reclaim_unmapped_iommu_4k_page_scoped_eof_allocator_quota_wf(pre, post, iommu_table, indices, pg_ptr, allc_ptr, cpu_id, node_addr);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp) && iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, iommu_table)) by {
        reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); reveal(iommu_table_tlb_entries_present);
    };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(post.it_mp.spec_index(iommu_table).view().to_u(LockStateU::Unlocked).mapping_4k =~= pre.it_mp.spec_index(iommu_table).view().to_u(LockStateU::Unlocked).mapping_4k);
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by {
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
        kernel_cpu_nonlock_fields_unchanged_for_equal(pre.cpu_arr, post.cpu_arr);
        kernel_process_nonlock_fields_unchanged_for_equal(pre.prc_mp, post.prc_mp);
    };
    kernel_endpoint_nonlock_fields_unchanged_for_equal(pre.edp_mp, post.edp_mp);
}

proof fn kill_retire_table_page_scoped_eof_subsystems_inv(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage.addr() == node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr),
        pagetable_objects_wf(post.pt_mp),
        iommu_table_objects_wf(post.it_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        page_array_wf(post.pg_arr),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures post.subsystems_inv(),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    assert(allocator_objects_wf(post.allc_4k_mp)) by { reveal(allocator_objects_wf); };
}

proof fn kill_retire_table_page_scoped_eof_table_pages(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        post.subsystems_inv(),
    ensures
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    if iommu {
        assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
        assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { reveal(iommu_table_pages_wf); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip(); };
    } else {
        assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(pagetable_pages_wf); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip(); };
        assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    }
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
}

proof fn kill_retire_table_page_scoped_eof_kernel_pages_owner(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        post.subsystems_inv(),
    ensures process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by {
        reveal(process_object_pages_owner_wf); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    };
}

proof fn kill_retire_table_page_scoped_eof_page_object_owner(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        post.subsystems_inv(),
    ensures page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
}

proof fn kill_retire_table_page_scoped_eof_page_relations(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.dom().contains(owner),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage.addr() == node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr),
        !iommu ==> page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), pre.pg_arr),
        post.subsystems_inv(),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    if iommu {
        assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
            page_pagetable_wf_preserved_for_nonmapped_page_change(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx);
        };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
    } else {
        assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
            page_pagetable_wf_preserved_for_nonmapped_page_change(post.pt_mp, post.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx);
        };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_nonmapped_page_change(pre.ctn_mp, pre.prc_mp, pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    }
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        let proc_ptr = if iommu { pre.it_mp.spec_index(table).view().prc_ptr } else { pre.pt_mp.spec_index(table).view().higher.prc_ptr };
        page_ptr_valid_implies_page_index_valid(); process_object_pages_owner_wf_at(pre.prc_mp, pre.pt_mp, pre.it_mp, pre.pg_arr, page_ptr2page_index(pg_ptr));
        reveal(process_pagetable_wf); reveal(process_iommu_table_wf); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, proc_ptr);
        reveal(container_kill_retire_wf); reveal(container_allocator_wf);
    };
    assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_global_pool_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf); reveal(page_array_wf);
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements; broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().insert_ensures(0, pg_ptr);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, pg_idx); };
}

proof fn kill_retire_table_page_scoped_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        pre.allc_4k_mp.dom().contains(allc_ptr),
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf); };
}

/// The retired page held no leaf, so every PCI mapping record and non-empty IO leaf stays.
proof fn kill_retire_table_page_scoped_eof_pci_mappings(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        pre.allc_4k_mp.dom().contains(allc_ptr),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        !iommu ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).leaves_present(),
        !iommu ==> pre.pt_mp.spec_index(table).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage.addr() == node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr),
        pagetable_objects_wf(post.pt_mp),
        iommu_table_objects_wf(post.it_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        page_array_wf(post.pg_arr),
        !iommu ==> page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), pre.pg_arr),
        !iommu ==> pre.pt_mp.spec_index(table).locking_thread() is Write,
        !iommu ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).no_user_l4_entry_resolves(),
        !iommu ==> pre.pt_mp.spec_index(table).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        post.allc_4k_mp.perms_wf(),
    ensures pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    reveal(pagetable_pci_mappings_wf);
}

/// No CPU caches a translation through the retired table page.
proof fn kill_retire_table_page_scoped_eof_cpu_tlb(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        !iommu ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).no_user_l4_entry_resolves(),
        !iommu ==> pre.pt_mp.spec_index(table).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
    ensures cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    reveal(cpu_tlb_wf); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
}

/// The table page leaving its zombie table for the cpu cache of its owner, whose 4K quota grows by one, keeps the kernel
/// invariant and every non-lock field of processes, threads, CPUs and endpoints.
pub(crate) proof fn kill_retire_table_page_scoped_eof(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
)
    requires
        pre.inv(),
        iommu ==> pre.it_mp.spec_index(table).view().did is None,
        kill_retire_table_page_scoped_eof_transition_framing(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr),
        page_ptr_valid(pg_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.dom().contains(owner),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        iommu ==> pre.it_mp.dom().contains(table) && pre.it_mp.spec_index(table).view().page_closure().contains(pg_ptr),
        !iommu ==> pre.pt_mp.dom().contains(table) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).page_closure().contains(pg_ptr),
        !iommu ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).leaves_present(),
        !iommu ==> pre.pt_mp.spec_index(table).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage.addr() == node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(node_addr),
        pagetable_objects_wf(post.pt_mp),
        iommu_table_objects_wf(post.it_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        page_array_wf(post.pg_arr),
        !iommu ==> page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), pre.pg_arr),
        !iommu ==> pre.pt_mp.spec_index(table).locking_thread() is Write,
        !iommu ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).no_user_l4_entry_resolves(),
        !iommu ==> pre.pt_mp.spec_index(table).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        !iommu ==> (whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).leaves_present() ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), table).leaves_present()),
        iommu ==> (pre.it_mp.spec_index(table).view().leaves_present() ==> post.it_mp.spec_index(table).view().leaves_present()),
{
    kill_retire_table_page_scoped_eof_subsystems_inv(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    kill_retire_table_page_scoped_eof_table_pages(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    kill_retire_table_page_scoped_eof_kernel_pages_owner(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    kill_retire_table_page_scoped_eof_page_object_owner(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    kill_retire_table_page_scoped_eof_page_relations(pre, post, iommu, table, pg_ptr, owner, allc_ptr, cpu_id, node_addr);
    kill_retire_table_page_scoped_eof_allocator_quota_wf(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    reveal(kill_retire_table_page_scoped_eof_transition_framing);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { unavailable_pages_stay_unavailable_implies_pci_bar_pages_unavailable_wf_preserved(pre.pci_bars.view(), pre.pg_arr, post.pg_arr); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { kill_retire_table_page_scoped_eof_pci_mappings(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pagetable_pci_and_proc_ptr_unchanged_implies_pci_function_ownership_wf_preserved(pre.irt.view(), pre.prc_mp, pre.pt_mp, post.pt_mp); };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        kill_retire_table_page_scoped_eof_cpu_tlb(pre, post, iommu, table, pg_ptr, allc_ptr, cpu_id, node_addr);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); reveal(cpu_structure_cache_wf);
    };
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by {
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
        kernel_cpu_nonlock_fields_unchanged_for_equal(pre.cpu_arr, post.cpu_arr);
        kernel_process_nonlock_fields_unchanged_for_equal(pre.prc_mp, post.prc_mp);
    };
    kernel_endpoint_nonlock_fields_unchanged_for_equal(pre.edp_mp, post.edp_mp);
}
}
