use vstd::prelude::*;
verus! {
use crate::*;

/// EOF closure of `new_empty`: an empty counter map satisfies pcid_counters_objects_wf.
pub(super) proof fn pcid_counters_map_new_empty_eof(post: PcidCountersUnLockedMap)
    requires post.dom().is_empty(),
    ensures pcid_counters_objects_wf(post),
{ reveal(pcid_counters_objects_wf); }

/// EOF closure of `insert_with_perm`: adding a table that sits at its key and satisfies its invariant keeps pcid_counters_objects_wf.
pub(super) proof fn pcid_counters_map_insert_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr, table: PcidCounters)
    requires
        pcid_counters_objects_wf(pre),
        post.view() == pre.view().insert(pcid_counters_table_ptr, table),
        post.dom() == pre.dom().insert(pcid_counters_table_ptr),
        table.addr() == pcid_counters_table_ptr,
        table.inv(),
    ensures pcid_counters_objects_wf(post),
{ reveal(pcid_counters_objects_wf); }

/// EOF closure of `remove_with_perm`: removing a table keeps pcid_counters_objects_wf, and the removed table sat at its key and satisfied its invariant.
pub(super) proof fn pcid_counters_map_remove_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr)
    requires
        pre.dom().contains(pcid_counters_table_ptr),
        post.view() == pre.view().remove(pcid_counters_table_ptr),
    ensures pcid_counters_objects_wf(pre) ==> pcid_counters_objects_wf(post) && pre.spec_index(pcid_counters_table_ptr).addr() == pcid_counters_table_ptr && pre.spec_index(pcid_counters_table_ptr).inv(),
{ reveal(pcid_counters_objects_wf); }

/// EOF closure of the counter-cell operations: replacing one cell by an initialized cell with the same address and index keeps pcid_counters_objects_wf.
pub(super) proof fn pcid_counters_map_cell_op_eof(pre: PcidCountersUnLockedMap, post: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid)
    requires
        pcid_counters_objects_wf(pre),
        pre.dom().contains(pcid_counters_table_ptr),
        pcid_valid(pcid),
        post.view() == pre.view().insert(pcid_counters_table_ptr, post.spec_index(pcid_counters_table_ptr)),
        post.spec_index(pcid_counters_table_ptr).backing_allocator() == pre.spec_index(pcid_counters_table_ptr).backing_allocator(),
        post.spec_index(pcid_counters_table_ptr).cells.view() == pre.spec_index(pcid_counters_table_ptr).cells.view().insert(pcid, post.spec_index(pcid_counters_table_ptr).cells.view()[pcid]),
        post.spec_index(pcid_counters_table_ptr).cells.view()[pcid].addr() == pre.spec_index(pcid_counters_table_ptr).cells.view()[pcid].addr(),
        post.spec_index(pcid_counters_table_ptr).cells.view()[pcid].is_init(),
        post.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().inv(),
        post.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index == pre.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index,
    ensures pcid_counters_objects_wf(post),
{
    reveal(pcid_counters_objects_wf);
    assert(post.spec_index(pcid_counters_table_ptr).inv()) by { pcid_counters_objects_wf_at(pre, pcid_counters_table_ptr); };
}
}
