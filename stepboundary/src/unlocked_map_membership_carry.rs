//! Actual nested-map membership calls carry the full relation using the raw membership guards.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn sched_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockSchedulerPtr, Tracked(lctx): Tracked<&LocalContext>, Tracked(perm): Tracked<PointsTo<Scheduler>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        !old(krnl).sched_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.sched_mp.insert_with_perm(key, Tracked(perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn sched_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockSchedulerPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<Scheduler>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).sched_mp.dom().contains(key),
        old(krnl).sched_mp.spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.sched_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_offline_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuOfflineFlagsPtr, Tracked(lctx): Tracked<&LocalContext>, Tracked(perm): Tracked<PointsTo<CpuOfflineFlags>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        !old(krnl).cpu_offline_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_offline_mp.insert_with_perm(key, Tracked(perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_offline_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuOfflineFlagsPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<CpuOfflineFlags>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_offline_mp.dom().contains(key),
        old(krnl).cpu_offline_mp.spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.cpu_offline_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, Tracked(perm): Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_4K>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        !old(krnl).allc_4k_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_4k_mp.insert_with_perm(key, Tracked(perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_4K>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.dom().contains(key),
        old(krnl).allc_4k_mp.spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_4k_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, Tracked(perm): Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_2M>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        !old(krnl).allc_2m_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_2m_mp.insert_with_perm(key, Tracked(perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_2m_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_2M>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_2m_mp.dom().contains(key),
        old(krnl).allc_2m_mp.spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_2m_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_1g_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, Tracked(perm): Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_1G>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        !old(krnl).allc_1g_mp.dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_1g_mp.insert_with_perm(key, Tracked(perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_1g_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_1G>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_1g_mp.dom().contains(key),
        old(krnl).allc_1g_mp.spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_1g_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

}
