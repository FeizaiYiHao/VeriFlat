use vstd::prelude::*;
use crate::*;
verus! {
/// The dirty map of every cpu is consistent: each live dirty entry names a process of the cpu's container that carries the
/// entry's PCID and owns the entry's page table (whose PCID then follows from `process_pagetable_wf`:
/// `cpu_dirty_map_wf_pagetable_at`), and every user PCID with a nonempty TLB or structure cache has a dirty entry.
pub open spec fn cpu_dirty_map_wf(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, prc_mp: ProcessLockedMap, cpu_arr: CpuLockedArray,
    cpu_tlb: CpuTLB, pcid_needflush: PcidNeedFlushArray) -> bool
{
    &&& cpu_dirty_map_process_in_cpu_container(ctn_mp, cpu_set_mp, cpu_arr, pcid_needflush, cpu_tlb)
    &&& cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb)
    &&& cpu_dirty_map_covers_nonempty_caches(cpu_arr, cpu_tlb)
}

/// The dirty entry of user PCID `pcid` on the valid cpu `cpu_id` is live: current, or with a nonempty TLB or structure cache and no flush pending.
pub open spec fn cpu_dirty_entry_live(cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_tlb: CpuTLB, cpu_id: CpuId, pcid: Pcid) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pcid_valid(pcid)
    &&& pcid != KERNEL_DEFAULT_PCID
    &&& (!pcid_needflush.spec_index(cpu_id, pcid).view().needflush && (!cpu_tlb.spec_index((cpu_id, pcid)).is_empty() || !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()))
        || cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid
}

/// The process of every live dirty entry belongs to the cpu's container.
// Proof dependency: `container_cpu_wf`, which relates each cpu to its owning container.
// No proof on main reads it; the proofs branch does (noninterference/u_facts/src/tlb.rs, `kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf`, needed by the usermem theorem), so do not remove it as unused.
#[verifier::opaque]
pub open spec fn cpu_dirty_map_process_in_cpu_container(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, cpu_arr: CpuLockedArray,
    pcid_needflush: PcidNeedFlushArray, cpu_tlb: CpuTLB) -> bool
    recommends
        container_cpu_wf(ctn_mp, cpu_set_mp, cpu_arr),
{
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)]
        cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid) is Some ==> {
                let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
                let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0;
                &&& ctn_mp.spec_index(cpu.owning_ctn).view_ghost().owned_prcs.contains(dirty_entry.prc_ptr)
            }
}

/// The page table of the live dirty entry of `pcid` on cpu `cpu_id` is in the page-table map and carries `pcid`: the entry's process
/// owns it and carries `pcid`, and `process_pagetable_wf` gives the table that PCID.
pub broadcast proof fn cpu_dirty_map_wf_pagetable_at(prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray,
    cpu_tlb: CpuTLB, cpu_id: CpuId, pcid: Pcid)
    requires
        cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb),
        process_pagetable_wf(prc_mp, pt_mp),
    ensures
        #![trigger cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb), process_pagetable_wf(prc_mp, pt_mp), cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)]
        cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid) is Some ==> {
            let pt_ptr = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            &&& pt_mp.dom().contains(pt_ptr)
            &&& pt_mp.spec_index(pt_ptr).view().higher.pcid_value() == pcid
        },
{ reveal(cpu_dirty_map_process_pcid_match); reveal(process_pagetable_wf); }

/// A live dirty key whose TLB or structure cache is nonempty has a dirty entry, and the entry's page table is in the page-table map:
/// `cpu_dirty_map_covers_nonempty_caches` gives the entry and `cpu_dirty_map_wf_pagetable_at` its table.
pub broadcast proof fn cpu_dirty_map_wf_nonempty_cache_at(prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray,
    cpu_tlb: CpuTLB, cpu_id: CpuId, pcid: Pcid)
    requires
        cpu_dirty_map_covers_nonempty_caches(cpu_arr, cpu_tlb),
        cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb),
        process_pagetable_wf(prc_mp, pt_mp),
    ensures
        #![trigger cpu_dirty_map_covers_nonempty_caches(cpu_arr, cpu_tlb), cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb), process_pagetable_wf(prc_mp, pt_mp), cpu_tlb.spec_index((cpu_id, pcid))]
        #![trigger cpu_dirty_map_covers_nonempty_caches(cpu_arr, cpu_tlb), cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb), process_pagetable_wf(prc_mp, pt_mp), cpu_tlb.structure_cache((cpu_id, pcid))]
        cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && (!cpu_tlb.spec_index((cpu_id, pcid)).is_empty() || !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()) ==> {
            let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
            &&& dirty_entry is Some
            &&& pt_mp.dom().contains(dirty_entry->Some_0.pt_ptr)
        },
{ reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match); reveal(process_pagetable_wf); }

/// Every live dirty key whose TLB, or whose structure cache, is nonempty has a dirty entry whose page table is in the page-table map,
/// stated per cache in the shape `cpu_tlb_wf` and `cpu_structure_cache_wf` quantify: `cpu_dirty_map_wf_nonempty_cache_at` at every key.
pub proof fn cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, cpu_arr: CpuLockedArray,
    pcid_needflush: PcidNeedFlushArray, cpu_tlb: CpuTLB)
    requires
        cpu_dirty_map_covers_nonempty_caches(cpu_arr, cpu_tlb),
        cpu_dirty_map_process_pcid_match(prc_mp, cpu_arr, pcid_needflush, cpu_tlb),
        process_pagetable_wf(prc_mp, pt_mp),
    ensures
        forall|cpu_id: CpuId, pcid: Pcid| #![trigger cpu_tlb.spec_index((cpu_id, pcid))]
            cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && !cpu_tlb.spec_index((cpu_id, pcid)).is_empty() ==> {
                let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
                &&& dirty_entry is Some
                &&& pt_mp.dom().contains(dirty_entry->Some_0.pt_ptr)
            },
        forall|cpu_id: CpuId, pcid: Pcid| #![trigger cpu_tlb.structure_cache((cpu_id, pcid))]
            cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty() ==> {
                let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
                &&& dirty_entry is Some
                &&& pt_mp.dom().contains(dirty_entry->Some_0.pt_ptr)
            },
{ broadcast use cpu_dirty_map_wf_nonempty_cache_at; }

/// Every user PCID whose TLB or structure cache on a cpu is nonempty has a dirty entry on that cpu.
#[verifier::opaque]
pub open spec fn cpu_dirty_map_covers_nonempty_caches(cpu_arr: CpuLockedArray, cpu_tlb: CpuTLB) -> bool {
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![auto]
        index_valid(NUM_CPUS, cpu_id)
            && pcid_valid(pcid)
            && pcid != KERNEL_DEFAULT_PCID
            && !cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
            ==>
            cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid) is Some
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger cpu_tlb.structure_cache((cpu_id, pcid))]
        index_valid(NUM_CPUS, cpu_id)
            && pcid_valid(pcid)
            && pcid != KERNEL_DEFAULT_PCID
            && !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
            ==>
            cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid) is Some
}

/// The process of every live dirty entry is in the process map, carries the entry's PCID, and owns the entry's page table.
#[verifier::opaque]
pub open spec fn cpu_dirty_map_process_pcid_match(prc_mp: ProcessLockedMap, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray,
    cpu_tlb: CpuTLB) -> bool
    recommends
        process_cpu_wf(prc_mp, cpu_arr)
{
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)]
        cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid) is Some ==> {
                let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0;
                &&& prc_mp.dom().contains(dirty_entry.prc_ptr)
                &&& prc_mp.spec_index(dirty_entry.prc_ptr).view().pcid == pcid
                &&& prc_mp.spec_index(dirty_entry.prc_ptr).view().pt_ptr == dirty_entry.pt_ptr
            }
}
}
