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

#[verifier::opaque]
pub open spec fn pcid_allocator_pcid_counters_partition_wf(allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap) -> bool {
    forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
        #![trigger pcid_allocator_counter_partition_entry(allocators, counters, allocator, pcid)]
        allocators.dom().contains(allocator) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            ==> pcid_allocator_counter_partition_entry(allocators, counters, allocator, pcid)
}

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

/// Distinct holders occupy distinct process pages, so the physical-page bound
/// supplies the arithmetic margin for one more holder.
pub proof fn pcid_counter_holders_bounded_wf_at(krnl: &KernelK, table: RwLockPcidCountersPtr, pcid: Pcid)
    requires
        krnl.inv(),
        process_pcid_counter_wf(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_cnt_mp),
        krnl.pcid_cnt_mp.dom().contains(table),
        pcid_valid(pcid),
    ensures
        krnl.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().count <= NUM_PAGES,
        krnl.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().count < usize::MAX,
{
    pcid_counters_perms_wf_at(krnl.pcid_cnt_mp, table);
    let cell = krnl.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view();
    let holders = cell.holders.view();
    let ptrs = holders.to_seq();
    holders.lemma_to_seq_len();
    holders.lemma_to_seq_no_duplicates();
    holders.lemma_to_seq_to_set_id();
    ptrs.to_set_ensures();
    assert forall|p: PagePtr| #[trigger] ptrs.contains(p) implies
        krnl.prc_mp.dom().contains(p) || krnl.thrd_mp.dom().contains(p) by {
        process_pcid_counter_wf_holder_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_cnt_mp, table, pcid, p);
    }
    distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(krnl, ptrs);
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
