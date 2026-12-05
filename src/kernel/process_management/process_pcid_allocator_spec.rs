use vstd::prelude::*;
use crate::*;

verus! {
/// Every process's PCID is represented in its container's counter table. The holders are
/// exactly the live processes of that container with that PCID.
#[verifier::opaque]
pub open spec fn process_pcid_counter_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, counters: PcidCountersUnLockedMap) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger prc_mp.dom().contains(p)] prc_mp.dom().contains(p) ==> {
        let process = prc_mp.spec_index(p);
        let ctn = process.view_rodata().view().owning_container;
        let pcid = process.view().pcid;
        let table = pcid_counters_ptr(ctn_mp.spec_index(ctn).view_rodata().view().pcid_allocator);
        &&& ctn_mp.dom().contains(ctn)
        &&& counters.dom().contains(table)
        &&& pcid_valid(pcid)
        &&& pcid == process.view_rodata().view().pcid
        &&& pcid != KERNEL_DEFAULT_PCID
        &&& counters.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p) == !process.view().zombie
    }
    &&& forall|table: RwLockPcidCountersPtr, pcid: Pcid, p: RwLockProcessPtr|
        #![trigger counters.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p)]
        counters.dom().contains(table) && pcid_valid(pcid)
            && counters.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p) ==> {
            let process = prc_mp.spec_index(p);
            let ctn = process.view_rodata().view().owning_container;
            &&& prc_mp.dom().contains(p)
            &&& !process.view().zombie
            &&& process.view().pcid == pcid
            &&& ctn == counters.spec_index(table).owning_container.view()
            &&& ctn_mp.dom().contains(ctn)
            &&& table == pcid_counters_ptr(ctn_mp.spec_index(ctn).view_rodata().view().pcid_allocator)
        }
}

/// A non-kernel PCID is free exactly when it has neither a live holder nor a pending
/// reservation. The allocator may retain a stale reservation while the count is nonzero.
pub open spec fn pcid_allocator_counter_partition_entry(
    allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap, allocator: RwLockPcidAllocatorPtr, pcid: Pcid,
) -> bool {
    let object = allocators.spec_index(allocator);
    let table = pcid_counters_ptr(allocator);
    let cell = counters.spec_index(table).cells.spec_index(pcid).view().view();
    &&& counters.dom().contains(table)
    &&& object.view().free_stack.view().contains(pcid)
        == (cell.count == 0 && !object.view_ghost().reserved.dom().contains(pcid))
}

// Proof dependency (confirmed): pcid_allocator_pcid_counters_wf supplies the allocator/table correspondence.
#[verifier::opaque]
pub open spec fn pcid_allocator_pcid_counters_partition_wf(allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap) -> bool {
    forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
        #![trigger pcid_allocator_counter_partition_entry(allocators, counters, allocator, pcid)]
        #![trigger allocators.spec_index(allocator).view().free_stack.view().contains(pcid)]
        allocators.dom().contains(allocator) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            ==> pcid_allocator_counter_partition_entry(allocators, counters, allocator, pcid)
}

/// A reserving thread names a zero-count cell. Once the child holds the cell, the
/// allocator's old reservation may remain until the last holder releases the PCID.
#[verifier::opaque]
pub open spec fn thread_pcid_counter_reservation_wf(
    containers: ContainerLockedMap, threads: ThreadLockedMap, allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap,
) -> bool {
    &&& forall|thread: RwLockThreadPtr| #![trigger threads.spec_index(thread).view().reserved_pcid]
        threads.dom().contains(thread) && threads.spec_index(thread).view().reserved_pcid.view() is Some ==> {
            let t = threads.spec_index(thread).view();
            let pcid = t.reserved_pcid.view()->Some_0;
            let allocator = containers.spec_index(t.owning_container).view_rodata().view().pcid_allocator;
            let table = pcid_counters_ptr(allocator);
            &&& containers.dom().contains(t.owning_container)
            &&& allocators.dom().contains(allocator)
            &&& counters.dom().contains(table)
            &&& pcid_valid(pcid)
            &&& pcid != KERNEL_DEFAULT_PCID
            &&& allocators.spec_index(allocator).view_ghost().reserved.dom().contains(pcid)
            &&& allocators.spec_index(allocator).view_ghost().reserved[pcid] == thread
            &&& counters.spec_index(table).cells.spec_index(pcid).view().view().count == 0
        }
    &&& forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
        #![trigger allocators.spec_index(allocator).view_ghost().reserved.dom().contains(pcid)]
        allocators.dom().contains(allocator) && allocators.spec_index(allocator).view_ghost().reserved.dom().contains(pcid) ==> {
            let object = allocators.spec_index(allocator);
            let table = pcid_counters_ptr(allocator);
            let thread = object.view_ghost().reserved[pcid];
            &&& pcid_valid(pcid)
            &&& pcid != KERNEL_DEFAULT_PCID
            &&& counters.dom().contains(table)
            &&& counters.spec_index(table).cells.spec_index(pcid).view().view().count == 0 ==> {
                &&& threads.dom().contains(thread)
                &&& threads.spec_index(thread).view().reserved_pcid.view() == Some(pcid)
                &&& threads.spec_index(thread).view().owning_container == object.view().owning_container.view()
            }
        }
}

}
