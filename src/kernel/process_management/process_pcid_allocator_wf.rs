use vstd::prelude::*;
use crate::*;

verus! {
/// process_pcid_counter_wf at one process: its PCID is valid, not the kernel's, its read-only PCID, and its container's counter lists it exactly when it is not a zombie.
pub proof fn process_pcid_counter_wf_process_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, prc_ptr: RwLockProcessPtr)
    requires
        process_pcid_counter_wf(ctn_mp, prc_mp, pcid_counters_mp),
        prc_mp.dom().contains(prc_ptr),
    ensures ({
        let process_lock = prc_mp.spec_index(prc_ptr);
        let ctn_ptr = process_lock.view_rodata().view().owning_ctn;
        let pcid = process_lock.view().pcid;
        let pcid_counters_table_ptr = pcid_counters_ptr(ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr);
        &&& ctn_mp.dom().contains(ctn_ptr)
        &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
        &&& pcid_valid(pcid)
        &&& pcid == process_lock.view_rodata().view().pcid
        &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr) == !process_lock.view().zombie
    }),
{ reveal(process_pcid_counter_wf); }

/// process_pcid_counter_wf at one holder of a counter: a live process of the table's container with that PCID.
pub proof fn process_pcid_counter_wf_holder_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, prc_ptr: RwLockProcessPtr)
    requires
        process_pcid_counter_wf(ctn_mp, prc_mp, pcid_counters_mp),
        pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
        pcid_valid(pcid),
        pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr),
    ensures
        prc_mp.dom().contains(prc_ptr),
        prc_mp.spec_index(prc_ptr).view().pcid == pcid,
        pcid_counters_table_ptr == pcid_counters_ptr(ctn_mp.spec_index(prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn).view_rodata().view().pcid_allc_ptr),
{ reveal(process_pcid_counter_wf); }

/// process_pcid_counter_wf, container_pcid_allocator_wf and pcid_allocator_pcid_counters_wf at one holder of a counter: a live
/// process of the table's container.
pub proof fn process_pcid_counter_wf_live_holder_at(
    ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap,
    pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, prc_ptr: RwLockProcessPtr,
)
    requires
        process_pcid_counter_wf(ctn_mp, prc_mp, pcid_counters_mp),
        container_pcid_allocator_wf(ctn_mp, pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(pcid_allc_mp, pcid_counters_mp),
        pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
        pcid_valid(pcid),
        pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr),
    ensures
        !prc_mp.spec_index(prc_ptr).view().zombie,
        prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn.view(),
        ctn_mp.dom().contains(prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn),
{ reveal(process_pcid_counter_wf); reveal(container_pcid_allocator_wf); reveal(pcid_allocator_pcid_counters_wf); }

/// pcid_free_stack_wf at one allocator and PCID: the PCID is on the free stack exactly when its counter is zero and it is not reserved.
pub proof fn pcid_free_stack_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid)
    requires
        pcid_free_stack_wf(pcid_allc_mp, pcid_counters_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
    ensures
        pcid_free_iff_unheld_and_unreserved(pcid_allc_mp, pcid_counters_mp, pcid_allc_ptr, pcid),
        pcid_counters_mp.dom().contains(pcid_counters_ptr(pcid_allc_ptr)),
        pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid)
            == (pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allc_ptr)).cells.spec_index(pcid).view().view().count == 0
                && !pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid)),
{ reveal(pcid_free_stack_wf); }

/// thread_pcid_counter_reservation_wf at one thread: its reserved PCID is recorded for it in its container's allocator and has a zero counter.
pub proof fn thread_pcid_counter_reservation_wf_thread_at(
    ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, pcid_allc_mp: PcidAllocatorLockedMap,
    pcid_counters_mp: PcidCountersUnLockedMap, thrd_ptr: RwLockThreadPtr,
)
    requires
        thread_pcid_counter_reservation_wf(ctn_mp, thrd_mp, pcid_allc_mp, pcid_counters_mp),
        thrd_mp.dom().contains(thrd_ptr),
    ensures
        thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is Some ==> ({
            let thread = thrd_mp.spec_index(thrd_ptr).view();
            let pcid = thread.reserved_pcid.view()->Some_0;
            let pcid_allc_ptr = ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().pcid_allc_ptr;
            let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
            &&& ctn_mp.dom().contains(thread.owning_ctn)
            &&& pcid_allc_mp.dom().contains(pcid_allc_ptr)
            &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
            &&& pcid_valid(pcid)
            &&& pcid != KERNEL_DEFAULT_PCID
            &&& pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid)
            &&& pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved[pcid] == thrd_ptr
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count == 0
        }),
{ reveal(thread_pcid_counter_reservation_wf); }
}
