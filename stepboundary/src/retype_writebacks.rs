//! Holdings across the production retype and publication calls.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn cpu_set_mp_retype_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: CpuSet,
    Tracked(perm): Tracked<PagePerm4k>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        !old(krnl).cpu_set_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        page_ptr_valid(key),
        value.inv(),
        vstd::layout::size_of::<CpuSetRwLock>() <= PAGE_SZ_4K,
        vstd::layout::align_of::<CpuSetRwLock>() <= PAGE_SZ_4K,
        old(lctx).typed_lock_entry(KernelObjId::CpuSet(key)) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_set_mp.retype_4k_and_insert(key, value, (), Ghost(()), Tracked(perm), Tracked(&mut *lctx), Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ep_mp_retype_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: Endpoint,
    Tracked(perm): Tracked<PagePerm4k>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).ep_mp.perms_wf(),
        !old(krnl).ep_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        page_ptr_valid(key),
        value.inv(),
        vstd::layout::size_of::<EndpointRwLock>() <= PAGE_SZ_4K,
        vstd::layout::align_of::<EndpointRwLock>() <= PAGE_SZ_4K,
        old(lctx).typed_lock_entry(KernelObjId::Endpoint(key)) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.ep_mp.retype_4k_and_insert(key, value, (), Ghost(()), Tracked(perm), Tracked(&mut *lctx), Ghost(KernelObjId::Endpoint(key)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pcid_allc_mp_retype_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: PcidAllocator,
    Tracked(perm): Tracked<PagePerm2m>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).pcid_allc_mp.perms_wf(),
        !old(krnl).pcid_allc_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        value.inv(),
        vstd::layout::size_of::<PcidAllocatorRwLock>() <= PAGE_SZ_2M,
        vstd::layout::align_of::<PcidAllocatorRwLock>() <= PAGE_SZ_2M,
        old(lctx).typed_lock_entry(KernelObjId::PcidAllocator(key)) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pcid_allc_mp.retype_2m_and_insert(key, value, (), Ghost(()), Tracked(perm), Tracked(&mut *lctx), Ghost(KernelObjId::PcidAllocator(key)), LockControl::Clear);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_retype_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: Thread, Ghost(ghost): Ghost<ThreadGhost>,
    Tracked(perm): Tracked<ThreadRegionPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        !old(krnl).thrd_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        page_ptr_valid(key),
        value.inv(),
        old(lctx).typed_lock_entry(KernelObjId::Thread(key)) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = retype_thread_region_and_insert(&mut krnl.thrd_mp, key, value, Ghost(ghost), Tracked(perm), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_retype_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: Process, rodata: ReadOnlyNode<ProcessRO>, ghost: ProcessGhost,
    Tracked(perm): Tracked<ProcessRegionPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).prc_mp.perms_wf(),
        !old(krnl).prc_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        page_ptr_valid(key),
        value.inv(),
        value.parent_linkedlist_node.addr() == process_parent_node_addr(key),
        value.children.view().no_duplicates(),
        !value.children.view().contains(key),
        value.uppertree_seq.view().no_duplicates(),
        value.uppertree_seq.view().len() == rodata.view().depth,
        old(krnl).prc_mp.typed_lock_map_aligned(old(lctx).process_lock_map(), old(lctx).thread_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.retype_page_to_process_and_insert(key, value, rodata, ghost, Tracked(perm), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// The process instantiation of the private generic region retype is reached during boot.
pub fn boot_process_region_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: PagePtr, value: Process,
    rodata: ReadOnlyNode<ProcessRO>, Ghost(ghost): Ghost<ProcessGhost>, Tracked(perm): Tracked<ProcessRegionPerm>,
    cpu_id: CpuId,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), cpu_id),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().is_empty(),
        perm.is_init(),
        perm.addr() == key,
        page_ptr_valid(key),
        value.inv(),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), cpu_id),
{
    retype_process_region_as_unlocked_singleton(&mut krnl.prc_mp, key, value, rodata, Ghost(ghost), Tracked(perm), cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, cpu_id)) by {
        reveal(other_threads_holdings_kept);
    };
}

} // verus!
