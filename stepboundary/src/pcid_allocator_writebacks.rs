//! Holdings at completion of the actual PCID allocator map writeback.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn pcid_allocator_map_alloc_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(allocator_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_allocator_perms_wf(old(krnl).pcid_allc_mp),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock,
        allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().pcid_is_free(pcid),
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().process_is_unallocated(prc_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    pcid_allocator_map_alloc(&mut krnl.pcid_allc_mp, allc_ptr, prc_ptr, pcid, Tracked(lctx), Tracked(allocator_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pcid_allocator_map_release_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(allocator_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_allocator_perms_wf(old(krnl).pcid_allc_mp),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock,
        allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().id_to_proc.view().spec_index(pcid as int).contains(prc_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    pcid_allocator_map_release(&mut krnl.pcid_allc_mp, allc_ptr, prc_ptr, pcid, Tracked(lctx), Tracked(allocator_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pcid_allocator_alloc_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(allocator_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_allocator_perms_wf(old(krnl).pcid_allc_mp),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock,
        allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().pcid_is_free(pcid),
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().process_is_unallocated(prc_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    assert(krnl.pcid_allc_mp.perms_wf() && krnl.pcid_allc_mp.spec_index(allc_ptr).is_init()
        && krnl.pcid_allc_mp.spec_index(allc_ptr).inv()) by {
        pcid_allocator_perms_wf_implies_map_perms_wf(krnl.pcid_allc_mp); pcid_allocator_perms_wf_at(krnl.pcid_allc_mp, allc_ptr);
    };
    let allocator = krnl.pcid_allc_mp.borrow_mut_typed(allc_ptr, Ghost(lctx.pcid_allocator_lock_map()), Tracked(lctx), Tracked(allocator_lock_perm));
    allocator.alloc(pcid, prc_ptr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// The concrete counter write alone preserves peers. The allocator invariant needs
/// the immediately following ghost update to the set of processes holding the PCID.
pub fn pcid_allocator_counter_set_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid, alloc: bool,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(allocator_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_allocator_perms_wf(old(krnl).pcid_allc_mp),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock,
        allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        alloc ==> old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().pcid_is_free(pcid),
        alloc ==> old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().process_is_unallocated(prc_ptr),
        !alloc ==> old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().id_to_proc.view().spec_index(pcid as int).contains(prc_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        !pcid_allocator_perms_wf(final(krnl).pcid_allc_mp),
{
    assert(krnl.pcid_allc_mp.perms_wf() && krnl.pcid_allc_mp.spec_index(allc_ptr).is_init()
        && krnl.pcid_allc_mp.spec_index(allc_ptr).inv()) by {
        pcid_allocator_perms_wf_implies_map_perms_wf(krnl.pcid_allc_mp); pcid_allocator_perms_wf_at(krnl.pcid_allc_mp, allc_ptr);
    };
    let allocator = krnl.pcid_allc_mp.borrow_mut_typed(allc_ptr, Ghost(lctx.pcid_allocator_lock_map()), Tracked(lctx), Tracked(allocator_lock_perm));
    if alloc {
        let old_counter = *allocator.ref_counters.get(pcid);
        allocator.ref_counters.set(pcid, old_counter + 1);
    } else {
        allocator.ref_counters.set(pcid, 0);
    }
    assert(!pcid_allocator_perms_wf(krnl.pcid_allc_mp)) by {
        broadcast use vstd::set::lemma_set_contains_len;
        if pcid_allocator_perms_wf(krnl.pcid_allc_mp) {
            pcid_allocator_perms_wf_at(krnl.pcid_allc_mp, allc_ptr);
        }
    };
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pcid_allocator_release_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(allocator_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_allocator_perms_wf(old(krnl).pcid_allc_mp),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock,
        allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).view().id_to_proc.view().spec_index(pcid as int).contains(prc_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    assert(krnl.pcid_allc_mp.perms_wf() && krnl.pcid_allc_mp.spec_index(allc_ptr).is_init()
        && krnl.pcid_allc_mp.spec_index(allc_ptr).inv()) by {
        pcid_allocator_perms_wf_implies_map_perms_wf(krnl.pcid_allc_mp); pcid_allocator_perms_wf_at(krnl.pcid_allc_mp, allc_ptr);
    };
    let allocator = krnl.pcid_allc_mp.borrow_mut_typed(allc_ptr, Ghost(lctx.pcid_allocator_lock_map()), Tracked(lctx), Tracked(allocator_lock_perm));
    allocator.release(pcid, prc_ptr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
