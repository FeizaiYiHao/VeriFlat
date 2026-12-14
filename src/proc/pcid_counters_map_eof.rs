use vstd::prelude::*;
verus! {
use crate::*;

pub(super) proof fn pcid_counters_map_new_empty_eof(post: PcidCountersUnLockedMap)
    requires post.dom().is_empty(),
    ensures pcid_counters_objects_wf(post),
{ reveal(pcid_counters_objects_wf); }

pub(super) proof fn pcid_counters_map_insert_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, ptr: RwLockPcidCountersPtr, table: PcidCounters)
    requires
        pcid_counters_objects_wf(pre),
        post.view() == pre.view().insert(ptr, table),
        post.dom() == pre.dom().insert(ptr),
        table.addr() == ptr,
        table.inv(),
    ensures pcid_counters_objects_wf(post),
{ reveal(pcid_counters_objects_wf); }

pub(super) proof fn pcid_counters_map_remove_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, ptr: RwLockPcidCountersPtr)
    requires
        pre.dom().contains(ptr),
        post.view() == pre.view().remove(ptr),
    ensures pcid_counters_objects_wf(pre) ==> pcid_counters_objects_wf(post) && pre.spec_index(ptr).addr() == ptr && pre.spec_index(ptr).inv(),
{ reveal(pcid_counters_objects_wf); }

pub(super) proof fn pcid_counters_map_cell_op_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, ptr: RwLockPcidCountersPtr, pcid: Pcid)
    requires
        pcid_counters_objects_wf(pre),
        pre.dom().contains(ptr),
        pcid_valid(pcid),
        post.view() == pre.view().insert(ptr, post.spec_index(ptr)),
        post.spec_index(ptr).backing_allocator() == pre.spec_index(ptr).backing_allocator(),
        post.spec_index(ptr).cells.view() == pre.spec_index(ptr).cells.view().insert(pcid, post.spec_index(ptr).cells.view()[pcid]),
        post.spec_index(ptr).cells.view()[pcid].addr() == pre.spec_index(ptr).cells.view()[pcid].addr(),
        post.spec_index(ptr).cells.view()[pcid].is_init(),
        post.spec_index(ptr).cells.spec_index(pcid).view().inv(),
        post.spec_index(ptr).cells.spec_index(pcid).view().view().index == pre.spec_index(ptr).cells.spec_index(pcid).view().view().index,
    ensures pcid_counters_objects_wf(post),
{
    reveal(pcid_counters_objects_wf);
    assert(post.spec_index(ptr).inv()) by { pcid_counters_objects_wf_at(pre, ptr); };
}
}
