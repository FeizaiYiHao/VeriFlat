use crate::*;
use vstd::prelude::*;

verus! {
/// EOF closure of wlock_pcid_counter / wunlock_pcid_counter: the invariant holds when only one counter cell's lock state changed.
pub(super) proof fn pcid_counter_lock_op_eof(pre: KernelK, post: KernelK, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid)
    requires
        pre.inv(),
        pcid_valid(pcid),
        post == (KernelK { pcid_counters_mp: post.pcid_counters_mp, ..pre }),
        pcid_counters_objects_wf(post.pcid_counters_mp),
        post.pcid_counters_mp.dom() == pre.pcid_counters_mp.dom(),
        post.pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr(),
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator(),
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn,
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth,
        forall|other: RwLockPcidCountersPtr| #![trigger post.pcid_counters_mp.spec_index(other)]
            post.pcid_counters_mp.dom().contains(other) && other != pcid_counters_table_ptr ==> post.pcid_counters_mp.spec_index(other) == pre.pcid_counters_mp.spec_index(other),
        forall|pcid: Pcid| #![trigger post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid)]
            pcid_valid(pcid) ==> post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view(),
        forall|table: RwLockPcidCountersPtr, pcid: Pcid, p: RwLockProcessPtr| #![trigger post.pcid_counters_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p)]
            post.pcid_counters_mp.dom().contains(table) && pcid_valid(pcid) ==> post.pcid_counters_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p)
                == pre.pcid_counters_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(p),
    ensures
        post.inv(),
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count <= NUM_PAGES,
        post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
{
    assert(post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count <= NUM_PAGES) by {
        pcid_counters_objects_wf_at(pre.pcid_counters_mp, pcid_counters_table_ptr);
        let cell = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
        let holders = cell.holders.view();
        let ptrs = holders.to_seq();
        holders.lemma_to_seq_len();
        holders.lemma_to_seq_no_duplicates();
        holders.lemma_to_seq_to_set_id();
        ptrs.to_set_ensures();
        assert(ptrs.to_set().subset_of(pre.prc_mp.dom())) by { reveal(process_pcid_counter_wf); };
        distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(&pre, ptrs);
    };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
}
}
