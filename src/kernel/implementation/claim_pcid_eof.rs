use vstd::prelude::*;
use crate::*;

verus! {
/// `claim_pcid` popped `pcid` from allocator `pcid_allc_ptr`, recorded it as reserved by `thrd_ptr`, and set that thread's
/// reservation; nothing else changed.
#[verifier::opaque]
pub open spec fn claim_pcid_eof_transition_framing(pre: KernelK, post: KernelK, pcid_allc_ptr: RwLockPcidAllocatorPtr, thrd_ptr: RwLockThreadPtr, pcid: Pcid) -> bool {
    &&& post == (KernelK { pcid_allc_mp: post.pcid_allc_mp, thrd_mp: post.thrd_mp, ..pre })
    &&& post.pcid_allc_mp.dom() == pre.pcid_allc_mp.dom()
    &&& post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, pcid_allc_ptr)
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().owning_ctn == pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view().owning_ctn
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().ctn_depth == pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view().ctn_depth
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().drop_last()
    &&& pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid)
    &&& !post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid)
    &&& forall|other: Pcid| #![trigger post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(other)]
        pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(other) <==> other == pcid || post.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(other)
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserve_ensures(&pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost(), pcid, thrd_ptr)
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread() == pre.pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread()
    &&& post.pcid_allc_mp.spec_index(pcid_allc_ptr).being_killed() == pre.pcid_allc_mp.spec_index(pcid_allc_ptr).being_killed()
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { reserved_pcid: Ghost(Some(pcid)), ..pre.thrd_mp.spec_index(thrd_ptr).view() })
    &&& post.thrd_mp.spec_index(thrd_ptr).view_ghost() == pre.thrd_mp.spec_index(thrd_ptr).view_ghost()
    &&& post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread()
    &&& post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed()
    &&& post.thrd_mp.spec_index(thrd_ptr).killer_info() == pre.thrd_mp.spec_index(thrd_ptr).killer_info()
}

/// `claim_pcid` takes `pcid` off the free stack of allocator `pcid_allc_ptr` and records its reservation there; every allocator keeps
/// its other free PCIDs and reservations.
proof fn claim_pcid_eof_other_allocator_entries_kept(pre: KernelK, post: KernelK, pcid_allc_ptr: RwLockPcidAllocatorPtr, thrd_ptr: RwLockThreadPtr, pcid: Pcid)
    requires claim_pcid_eof_transition_framing(pre, post, pcid_allc_ptr, thrd_ptr, pcid),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa) ==> (post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)
                <==> pre.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p) || (pa == pcid_allc_ptr && p == pcid)),
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa) ==> (post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p)
                <==> pre.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p) && !(pa == pcid_allc_ptr && p == pcid)),
{
    reveal(claim_pcid_eof_transition_framing);
}

/// Closes `inv()` after `claim_pcid` from the entry invariants and its transition summary.
pub(super) proof fn claim_pcid_eof_inv(pre: KernelK, post: KernelK, pcid_allc_ptr: RwLockPcidAllocatorPtr, thrd_ptr: RwLockThreadPtr, pcid: Pcid)
    requires
        pre.inv(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !pre.pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid),
        pre.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        claim_pcid_eof_transition_framing(pre, post, pcid_allc_ptr, thrd_ptr, pcid),
        pcid_allocator_objects_wf(post.pcid_allc_mp),
        pcid_allocator_reservations_wf(post.pcid_allc_mp),
        thread_objects_wf(post.thrd_mp),
    ensures
        post.inv(),
{
    reveal(claim_pcid_eof_transition_framing);
    let mid = KernelK { thrd_mp: post.thrd_mp, ..pre };
    assert(mid.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, mid); };
    assert(post.memory_management_inv()) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(mid.pcid_allc_mp, post.pcid_allc_mp, mid.pg_arr, post.pg_arr); };
    assert(post.process_management_inv()) by {
        thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp);
        thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp);
        thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp);
        container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp);
        thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp);
        container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        process_thread_wf_preserved_for_thread_process_management_fields(post.prc_mp, pre.thrd_mp, post.thrd_mp);
        thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr);
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
        assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
        pcid_free_stack_wf_at(pre.pcid_allc_mp, pre.pcid_counters_mp, pcid_allc_ptr, pcid);
        assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by {
            claim_pcid_eof_other_allocator_entries_kept(pre, post, pcid_allc_ptr, thrd_ptr, pcid); reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf);
        };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
            container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            claim_pcid_eof_other_allocator_entries_kept(pre, post, pcid_allc_ptr, thrd_ptr, pcid); reveal(thread_pcid_counter_reservation_wf);
        };
    };
}
}
