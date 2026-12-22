use vstd::prelude::*;
use crate::*;

verus! {
/// Every process's PCID is represented in its container's counter table. The holders are
/// exactly the live processes of that container with that PCID.
#[verifier::opaque]
pub open spec fn process_pcid_counter_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap) -> bool {
    &&& forall|p: RwLockProcessPtr|
        #![trigger prc_mp.dom().contains(p)]
        prc_mp.dom().contains(p) ==> {
            let process_lock = prc_mp.spec_index(p);
            let ctn_ptr = process_lock.view_rodata().view().owning_ctn;
            let pcid = process_lock.view().pcid;
            let pcid_counters_table_ptr = pcid_counters_ptr(ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr);
            &&& ctn_mp.dom().contains(ctn_ptr)
            &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
            &&& pcid_valid(pcid)
            &&& pcid == process_lock.view_rodata().view().pcid
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(p) == !process_lock.view().zombie
        }
    &&& forall|table: RwLockPcidCountersPtr, pcid: Pcid, p: RwLockProcessPtr|
        #![trigger pcid_counters_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p)]
        pcid_counters_mp.dom().contains(table)
            && pcid_valid(pcid)
            && pcid_counters_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p)
            ==> {
                let process_lock = prc_mp.spec_index(p);
                let ctn_ptr = process_lock.view_rodata().view().owning_ctn;
                &&& prc_mp.dom().contains(p)
                &&& process_lock.view().pcid == pcid
                &&& table == pcid_counters_ptr(ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr)
            }
}

/// `pcid` is on the free stack of the allocator `pcid_allc_ptr` exactly when its counter is zero (no live process holds it)
/// and the allocator records no reservation for it.
pub open spec fn pcid_free_iff_unheld_and_unreserved(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid) -> bool {
    let pcid_allocator_lock = pcid_allc_mp.spec_index(pcid_allc_ptr);
    let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
    let counter = pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
    &&& pcid_allocator_lock.view().free_stack.view().contains(pcid) == (counter.count == 0 && !pcid_allocator_lock.view_ghost().reserved.dom().contains(pcid))
}

/// For every allocator and every valid non-kernel PCID: the PCID is on the free stack exactly when its counter is zero and
/// the allocator records no reservation for it.
// Proof dependency (confirmed): pcid_allocator_pcid_counters_wf supplies the allocator/table correspondence.
#[verifier::opaque]
pub open spec fn pcid_free_stack_wf(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap) -> bool {
    forall|pa: RwLockPcidAllocatorPtr, pcid: Pcid|
        #![trigger pcid_free_iff_unheld_and_unreserved(pcid_allc_mp, pcid_counters_mp, pa, pcid)]
        #![trigger pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid)]
        pcid_allc_mp.dom().contains(pa)
            && pcid_valid(pcid)
            && pcid != KERNEL_DEFAULT_PCID
            ==>
            pcid_free_iff_unheld_and_unreserved(pcid_allc_mp, pcid_counters_mp, pa, pcid)
}

/// A thread with a reserved PCID is recorded as its reserver in its container's allocator, and the PCID's counter is zero.
/// A recorded reservation whose counter is zero belongs to a thread of that container that still reserves the PCID; once
/// the counter is nonzero the record may be stale and stays until the last holder releases the PCID.
#[verifier::opaque]
pub open spec fn thread_pcid_counter_reservation_wf(ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap) -> bool {
    &&& forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().reserved_pcid]
        thrd_mp.dom().contains(t)
            && thrd_mp.spec_index(t).view().reserved_pcid.view() is Some
            ==> {
                let thread = thrd_mp.spec_index(t).view();
                let pcid = thread.reserved_pcid.view()->Some_0;
                let pcid_allc_ptr = ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().pcid_allc_ptr;
                let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
                &&& ctn_mp.dom().contains(thread.owning_ctn)
                &&& pcid_allc_mp.dom().contains(pcid_allc_ptr)
                &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
                &&& pcid_valid(pcid)
                &&& pcid != KERNEL_DEFAULT_PCID
                &&& pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid)
                &&& pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.spec_index(pcid) == t
                &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count == 0
            }
    &&& forall|pa: RwLockPcidAllocatorPtr, pcid: Pcid|
        #![trigger pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(pcid)]
        pcid_allc_mp.dom().contains(pa)
            && pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(pcid)
            ==> {
                let pcid_allocator_lock = pcid_allc_mp.spec_index(pa);
                let pcid_counters_table_ptr = pcid_counters_ptr(pa);
                let thrd_ptr = pcid_allocator_lock.view_ghost().reserved.spec_index(pcid);
                &&& pcid_valid(pcid)
                &&& pcid != KERNEL_DEFAULT_PCID
                &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
                &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count == 0 ==> {
                    &&& thrd_mp.dom().contains(thrd_ptr)
                    &&& thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() == Some(pcid)
                    &&& thrd_mp.spec_index(thrd_ptr).view().owning_ctn == pcid_allocator_lock.view().owning_ctn.view()
                }
            }
}

}
