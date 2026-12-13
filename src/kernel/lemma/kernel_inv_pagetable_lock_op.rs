use vstd::prelude::*;
use crate::*;

verus! {
/// Every page table keeps its payload, so with an unchanged window half every whole table is unchanged.
pub open spec fn pagetable_invariant_fields_unchanged(pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|pt_ptr: RwLockPageTableRoot| #![trigger pre.spec_index(pt_ptr).view()] #![trigger post.spec_index(pt_ptr).view()] pre.dom().contains(pt_ptr) ==> post.spec_index(pt_ptr).view().higher == pre.spec_index(pt_ptr).view().higher
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger whole_pagetable(pre, pt_lower, pt_ptr)]
        #![trigger whole_pagetable(post, pt_lower, pt_ptr)]
        pre.dom().contains(pt_ptr) ==> whole_pagetable(post, pt_lower, pt_ptr) == whole_pagetable(pre, pt_lower, pt_ptr)
}

pub proof fn pagetable_lock_op_implies_pagetable_invariant_fields_unchanged(pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap, changed: RwLockPageTableRoot)
    requires
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).view().higher == pre.spec_index(changed).view().higher,
    ensures
        pagetable_invariant_fields_unchanged(pre, post, pt_lower),
{
}

pub proof fn lock_op_implies_pagetable_objects_wf_preserved_forall()
    ensures
        forall|pre: PageTableLockedMap, post: PageTableLockedMap, changed: RwLockPageTableRoot|
            #![trigger pagetable_objects_wf(pre), pagetable_objects_wf(post), post.spec_index(changed)]
            pagetable_objects_wf(pre) && pre.dom().contains(changed) && post.perms_wf() && post.unchanged_except(&pre, changed) && post.spec_index(changed).inv() ==> pagetable_objects_wf(post),
{ reveal(pagetable_objects_wf); }

pub proof fn pagetable_invariant_fields_unchanged_implies_process_pagetable_wf_preserved_forall()
    ensures
        forall|process_map: ProcessLockedMap, pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap|
            #![trigger process_pagetable_wf(process_map, pre), process_pagetable_wf(process_map, post), pagetable_invariant_fields_unchanged(pre, post, pt_lower)]
            process_pagetable_wf(process_map, pre) && pagetable_invariant_fields_unchanged(pre, post, pt_lower) ==> process_pagetable_wf(process_map, post),
{ reveal(process_pagetable_wf); }

pub proof fn pagetable_invariant_fields_unchanged_implies_page_mappings_pagetable_wf_preserved_forall()
    ensures
        forall|pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap, page_array: PageLockedArray|
            #![trigger page_mappings_pagetable_wf(pre, pt_lower, page_array), page_mappings_pagetable_wf(post, pt_lower, page_array)]
            page_mappings_pagetable_wf(pre, pt_lower, page_array) && pagetable_invariant_fields_unchanged(pre, post, pt_lower) ==> page_mappings_pagetable_wf(post, pt_lower, page_array),
{ reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); }

pub proof fn container_process_page_pagetable_wf_preserved_for_pagetable_fields()
    ensures
        forall|container_map: ContainerLockedMap, process_map: ProcessLockedMap, pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap, page_array: PageLockedArray|
            #![trigger container_process_page_pagetable_wf(container_map, process_map, pre, page_array), container_process_page_pagetable_wf(container_map, process_map, post, page_array), pagetable_invariant_fields_unchanged(pre, post, pt_lower)]
            container_process_page_pagetable_wf(container_map, process_map, pre, page_array) && process_pagetable_wf(process_map, pre) && page_mappings_pagetable_wf(pre, pt_lower, page_array)
                && container_owned_pages_wf(container_map, page_array) && pagetable_invariant_fields_unchanged(pre, post, pt_lower)
                ==> container_process_page_pagetable_wf(container_map, process_map, post, page_array),
{ reveal(container_process_page_pagetable_wf); }

pub proof fn pagetable_invariant_fields_unchanged_implies_pagetable_pages_wf_preserved_forall()
    ensures
        forall|pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap, page_array: PageLockedArray|
            #![trigger pagetable_pages_wf(pre, pt_lower, page_array), pagetable_pages_wf(post, pt_lower, page_array)]
            pagetable_pages_wf(pre, pt_lower, page_array) && pagetable_invariant_fields_unchanged(pre, post, pt_lower) ==> pagetable_pages_wf(post, pt_lower, page_array),
{ reveal(pagetable_pages_wf); }

pub proof fn pagetable_invariant_fields_unchanged_implies_cpu_dirty_map_wf_preserved_forall()
    ensures
        forall|container_map: ContainerLockedMap, cpu_set_map: CpuSetLockedMap, process_map: ProcessLockedMap, cpu_array: CpuLockedArray, needflush: PcidNeedFlushArray, cpu_tlb: CpuTLB, pre: PageTableLockedMap, post: PageTableLockedMap,
            pt_lower: PageTableLowerMap|
            #![trigger cpu_dirty_map_wf(container_map, cpu_set_map, process_map, cpu_array, cpu_tlb, pre, needflush), cpu_dirty_map_wf(container_map, cpu_set_map, process_map, cpu_array, cpu_tlb, post, needflush), pagetable_invariant_fields_unchanged(pre, post, pt_lower)]
            cpu_dirty_map_wf(container_map, cpu_set_map, process_map, cpu_array, cpu_tlb, pre, needflush) && pagetable_invariant_fields_unchanged(pre, post, pt_lower)
                ==> cpu_dirty_map_wf(container_map, cpu_set_map, process_map, cpu_array, cpu_tlb, post, needflush),
{ reveal(cpu_dirty_map_pagetable_pcid_match); }

pub proof fn pagetable_invariant_fields_unchanged_implies_cpu_tlb_wf_preserved_forall()
    ensures
        forall|cpu_tlb: CpuTLB, needflush: PcidNeedFlushArray, cpu_array: CpuLockedArray, pre: PageTableLockedMap, post: PageTableLockedMap, pt_lower: PageTableLowerMap|
            #![trigger cpu_tlb_wf(cpu_tlb, pre, pt_lower, cpu_array, needflush), cpu_tlb_wf(cpu_tlb, post, pt_lower, cpu_array, needflush)]
            cpu_tlb_wf(cpu_tlb, pre, pt_lower, cpu_array, needflush) && pagetable_invariant_fields_unchanged(pre, post, pt_lower) ==> cpu_tlb_wf(cpu_tlb, post, pt_lower, cpu_array, needflush),
{ reveal(cpu_tlb_wf); }
}
