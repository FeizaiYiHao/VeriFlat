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

/// process_pcid_counter_wf survives a container-map change that keeps the containers' invariant fields.
pub proof fn container_invariant_fields_unchanged_implies_process_pcid_counter_wf_preserved_forall()
    ensures
        forall|pre: ContainerLockedMap, post: ContainerLockedMap, process_map: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap|
            #![trigger process_pcid_counter_wf(pre, process_map, pcid_counters_mp), process_pcid_counter_wf(post, process_map, pcid_counters_mp)]
            process_pcid_counter_wf(pre, process_map, pcid_counters_mp) && container_process_wf(pre, process_map) && container_invariant_fields_unchanged(pre, post) ==> process_pcid_counter_wf(post, process_map, pcid_counters_mp),
{ reveal(process_pcid_counter_wf); }

/// process_pcid_counter_wf survives a process-map change that keeps every process field except the quotas.
pub proof fn process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved()
    ensures
        forall|container_map: ContainerLockedMap, pre: ProcessLockedMap, post: ProcessLockedMap, pcid_counters_mp: PcidCountersUnLockedMap|
            #![trigger process_pcid_counter_wf(container_map, pre, pcid_counters_mp), process_pcid_counter_wf(container_map, post, pcid_counters_mp)]
            process_pcid_counter_wf(container_map, pre, pcid_counters_mp) && process_invariant_fields_except_quota_unchanged(pre, post) ==> process_pcid_counter_wf(container_map, post, pcid_counters_mp),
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
