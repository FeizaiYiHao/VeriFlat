use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

verus! {
pub proof fn container_pcid_allocator_wf_preserved_for_container_fields()
    ensures
        forall|pre: ContainerLockedMap, post: ContainerLockedMap, pcid_allocator_map: PcidAllocatorLockedMap|
            #![trigger container_pcid_allocator_wf(pre, pcid_allocator_map), container_pcid_allocator_wf(post, pcid_allocator_map)]
            container_pcid_allocator_wf(pre, pcid_allocator_map) && container_invariant_fields_unchanged(pre, post) ==> container_pcid_allocator_wf(post, pcid_allocator_map),
{ reveal(container_pcid_allocator_wf); }

pub proof fn container_invariant_fields_unchanged_implies_process_pcid_counter_wf_preserved_forall()
    ensures
        forall|pre: ContainerLockedMap, post: ContainerLockedMap, process_map: ProcessLockedMap, counters: PcidCountersUnLockedMap|
            #![trigger process_pcid_counter_wf(pre, process_map, counters), process_pcid_counter_wf(post, process_map, counters)]
            process_pcid_counter_wf(pre, process_map, counters) && container_process_wf(pre, process_map) && container_invariant_fields_unchanged(pre, post) ==> process_pcid_counter_wf(post, process_map, counters),
{ reveal(process_pcid_counter_wf); }

pub proof fn process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved()
    ensures
        forall|container_map: ContainerLockedMap, pre: ProcessLockedMap, post: ProcessLockedMap, counters: PcidCountersUnLockedMap|
            #![trigger process_pcid_counter_wf(container_map, pre, counters), process_pcid_counter_wf(container_map, post, counters)]
            process_pcid_counter_wf(container_map, pre, counters) && process_invariant_fields_except_quota_unchanged(pre, post) ==> process_pcid_counter_wf(container_map, post, counters),
{ reveal(process_pcid_counter_wf); }
pub proof fn pcid_allocator_pages_wf_preserved_for_page_state_eq(pre_pcid_allocator_map: PcidAllocatorLockedMap, post_pcid_allocator_map: PcidAllocatorLockedMap, pre: PageLockedArray, post: PageLockedArray)
    requires
        pcid_allocator_pages_wf(pre_pcid_allocator_map, pre),
        post_pcid_allocator_map.dom() == pre_pcid_allocator_map.dom(),
        forall|pg_idx: PageIndex|
            #![trigger post.spec_index(pg_idx).view().view().state]
            index_valid(NUM_PAGES, pg_idx) && {
                ||| pre.spec_index(pg_idx).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }
                ||| post.spec_index(pg_idx).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }
            } ==> post.spec_index(pg_idx).view().view().state == pre.spec_index(pg_idx).view().view().state,
    ensures
        pcid_allocator_pages_wf(post_pcid_allocator_map, post),
{ reveal(pcid_allocator_pages_wf); }
}
