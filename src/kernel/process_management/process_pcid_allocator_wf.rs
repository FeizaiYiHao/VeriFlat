use vstd::prelude::*;
use crate::*;

verus! {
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
        &&& pcid != KERNEL_DEFAULT_PCID
        &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr) == !process_lock.view().zombie
    }),
{ reveal(process_pcid_counter_wf); }

pub proof fn process_pcid_counter_wf_holder_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, prc_ptr: RwLockProcessPtr)
    requires
        process_pcid_counter_wf(ctn_mp, prc_mp, pcid_counters_mp),
        pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
        pcid_valid(pcid),
        pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr),
    ensures
        prc_mp.dom().contains(prc_ptr),
        !prc_mp.spec_index(prc_ptr).view().zombie,
        prc_mp.spec_index(prc_ptr).view().pcid == pcid,
        prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn.view(),
        ctn_mp.dom().contains(prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn),
        pcid_counters_table_ptr == pcid_counters_ptr(ctn_mp.spec_index(prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn).view_rodata().view().pcid_allc_ptr),
{ reveal(process_pcid_counter_wf); }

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
