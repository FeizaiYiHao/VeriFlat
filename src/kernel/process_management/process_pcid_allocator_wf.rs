use vstd::prelude::*;
use crate::*;

verus! {
pub proof fn process_pcid_counter_wf_process_at(
    ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, counters: PcidCountersUnLockedMap, p: RwLockProcessPtr,
)
    requires process_pcid_counter_wf(ctn_mp, prc_mp, counters), prc_mp.dom().contains(p),
    ensures ({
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
    }),
{ reveal(process_pcid_counter_wf); }

pub proof fn process_pcid_counter_wf_holder_at(
    ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, counters: PcidCountersUnLockedMap,
    table: RwLockPcidCountersPtr, pcid: Pcid, p: RwLockProcessPtr,
)
    requires
        process_pcid_counter_wf(ctn_mp, prc_mp, counters),
        counters.dom().contains(table),
        pcid_valid(pcid),
        counters.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p),
    ensures
        prc_mp.dom().contains(p),
        !prc_mp.spec_index(p).view().zombie,
        prc_mp.spec_index(p).view().pcid == pcid,
        prc_mp.spec_index(p).view_rodata().view().owning_container == counters.spec_index(table).owning_container.view(),
        ctn_mp.dom().contains(prc_mp.spec_index(p).view_rodata().view().owning_container),
        table == pcid_counters_ptr(ctn_mp.spec_index(prc_mp.spec_index(p).view_rodata().view().owning_container).view_rodata().view().pcid_allocator),
{ reveal(process_pcid_counter_wf); }

pub proof fn pcid_allocator_pcid_counters_partition_wf_at(
    allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap, allocator: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pcid_allocator_pcid_counters_partition_wf(allocators, counters),
        allocators.dom().contains(allocator),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
    ensures
        pcid_allocator_counter_partition_entry(allocators, counters, allocator, pcid),
        counters.dom().contains(pcid_counters_ptr(allocator)),
        allocators.spec_index(allocator).view().free_stack.view().contains(pcid)
            == (counters.spec_index(pcid_counters_ptr(allocator)).cells.spec_index(pcid).view().view().count == 0
                && !allocators.spec_index(allocator).view_ghost().reserved.dom().contains(pcid)),
{ reveal(pcid_allocator_pcid_counters_partition_wf); }

pub proof fn thread_pcid_counter_reservation_wf_thread_at(
    containers: ContainerLockedMap, threads: ThreadLockedMap, allocators: PcidAllocatorLockedMap,
    counters: PcidCountersUnLockedMap, thread: RwLockThreadPtr,
)
    requires
        thread_pcid_counter_reservation_wf(containers, threads, allocators, counters),
        threads.dom().contains(thread),
    ensures
        threads.spec_index(thread).view().reserved_pcid.view() is Some ==> ({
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
        }),
{ reveal(thread_pcid_counter_reservation_wf); }
}
