use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
pub use super::claim_pcid_eof::claim_pcid_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::claim_pcid_eof::claim_pcid_eof_inv;

verus! {
/// With the PCID allocator `pcid_allc_ptr` of the container of the write-held thread `thrd_ptr` write-held: pops a free
/// PCID and reserves it for that thread; returns None, changing nothing, when no PCID is free.
pub fn claim_pcid(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, pcid_allc_ptr: RwLockPcidAllocatorPtr, thrd_ptr: RwLockThreadPtr,
    Tracked(allocator_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
) -> (ret: Option<Pcid>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), lctx),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container).view_rodata().view().pcid_allocator == pcid_allc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), pcid_allc_ptr, TypedLockMode::Write),
        allocator_lock_perm.state() is WriteLock && allocator_lock_perm.thread_id() == lctx.thread_id(),
        allocator_lock_perm.lock_id() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == lctx.thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), lctx),
        *final(krnl) == (KernelK { pcid_allc_mp: final(krnl).pcid_allc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) }),
        old(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
        ret is None <==> old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().len() == 0,
        ret is None ==> *final(krnl) == *old(krnl),
        ret is Some ==> claim_pcid_eof_transition_framing(*old(krnl), *final(krnl), pcid_allc_ptr, thrd_ptr, ret->Some_0),
        ret is Some ==> ret->Some_0 == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().last(),
        ret is Some ==> final(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().drop_last(),
        ret is Some ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { reserved_pcid: Ghost(Some(ret->Some_0)), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).pcid_allc_mp.unchanged_except(&old(krnl).pcid_allc_mp, pcid_allc_ptr),
        final(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread(),
        final(krnl).pcid_allc_mp.lock_id_by_key(pcid_allc_ptr) == old(krnl).pcid_allc_mp.lock_id_by_key(pcid_allc_ptr),
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
{
    proof {
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
        container_pcid_allocator_wf_container_at(krnl.ctn_mp, krnl.pcid_allc_mp, krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container);
    }
    let ret = pcid_allocator_map_claim(&mut krnl.pcid_allc_mp, pcid_allc_ptr, thrd_ptr, Tracked(lctx), Tracked(allocator_lock_perm));
    if ret.is_none() {
        proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_for_equal; }; }
        return ret;
    }
    let pcid = ret.unwrap();
    proof { thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); }
    thread_map_set_reserved_pcid(&mut krnl.thrd_mp, thrd_ptr, Ghost(Some(pcid)), Tracked(lctx), Tracked(thread_lock_perm));
    proof {
        assert(typed_lock_maps_aligned(krnl, lctx)) by { lock_id_fields_eq_implies_eq(); };
        assert(claim_pcid_eof_transition_framing(*old(krnl), *krnl, pcid_allc_ptr, thrd_ptr, pcid)) by { reveal(claim_pcid_eof_transition_framing); };
        claim_pcid_eof_inv(*old(krnl), *krnl, pcid_allc_ptr, thrd_ptr, pcid);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
            reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
        };
    }
    ret
}
}
