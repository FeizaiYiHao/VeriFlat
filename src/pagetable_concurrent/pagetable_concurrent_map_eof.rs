use vstd::prelude::*;
verus! {
use crate::*;

impl WholePageTable {
    /// Operation-state summary of `map_4k_page`: entry `target_l1i` of the L1 map `target_l1_p` now maps `target_entry`
    /// and the 4K mapping records it at that address; the big-lock payload and every other window-half field are unchanged.
    #[verifier::opaque]
    pub open spec fn map_4k_page_eof_transition_framing(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index,
        target_l1_p: PageMapPtr, target_entry: MapEntry) -> bool {
        let l2_p = pre.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr;
        &&& post.higher == pre.higher
        &&& post.lower == (PageTableLower { l2_tables: post.lower.l2_tables, mapping_4k: post.lower.mapping_4k, ..pre.lower })
        &&& post.lower.l2_tables.dom() == pre.lower.l2_tables.dom()
        &&& forall|p: PageMapPtr| #![trigger post.lower.l2_tables.spec_index(p)] p != l2_p ==> post.lower.l2_tables.spec_index(p) == pre.lower.l2_tables.spec_index(p)
        &&& post.lower.l2_tables.spec_index(l2_p).addr() == l2_p && post.lower.l2_tables.spec_index(l2_p).is_init()
        &&& post.lower.l2_page_map(l2_p).addr() == l2_p
        &&& forall|p: PageMapPtr, i: L2Index| #![trigger post.lower.l2_page_map(p).entry_lock(i)]
            p == l2_p && i != target_l2i ==> post.lower.l2_page_map(p).entry_lock(i) == pre.lower.l2_page_map(p).entry_lock(i)
        &&& post.lower.l2_entry(l2_p, target_l2i) == pre.lower.l2_entry(l2_p, target_l2i)
        &&& post.lower.l2_locking_thread(l2_p, target_l2i) == pre.lower.l2_locking_thread(l2_p, target_l2i)
        &&& pre.lower.l2_page_map(l2_p).entry_lock(target_l2i).l1_table() is Some && pre.lower.l1_table(l2_p, target_l2i).addr() == target_l1_p
        &&& post.lower.l2_page_map(l2_p).entry_lock(target_l2i).l1_table() is Some
        &&& post.lower.l1_table(l2_p, target_l2i).addr() == target_l1_p
        &&& post.lower.l1_table(l2_p, target_l2i).is_init()
        &&& post.lower.l1_page_map(l2_p, target_l2i).wf()
        &&& forall|p: PageMapPtr, i: L2Index, j: L1Index| #![trigger post.lower.l1_page_map(p, i).spec_index(j)]
            p == l2_p && i == target_l2i && pei_valid(j) && j != target_l1i ==> post.lower.l1_page_map(p, i).spec_index(j) =~= pre.lower.l1_page_map(p, i).spec_index(j)
        &&& post.lower.l1_page_map(l2_p, target_l2i).spec_index(target_l1i) =~= (PageEntry { addr: target_entry.addr,
            perm: PageEntryPerm { is_io: target_entry.is_io, present: true, ps: false, write: target_entry.write, execute_disable: target_entry.execute_disable, user: true, kernel_present: true } })
        &&& post.lower.mapping_4k == pre.lower.mapping_4k.insert(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)), target_entry)
    }

    /// EOF closure of `map_4k_page`: every page-table invariant leaf.
    pub(super) proof fn map_4k_page_eof(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.wf(),
            pre.kernel_l4_end() <= target_l4i && pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            va_4k_valid(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))),
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            pre.lower.l1_rev_mp.dom().contains(target_l1_p),
            mapping_4k_target_valid(target_entry.addr, target_entry.is_io),
            target_entry.present,
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.wf(),
            pre.lower.hidden_l1_tables_in_locked_windows() ==> post.lower.hidden_l1_tables_in_locked_windows(),
    {
        assert(post.va_addr_valid()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); };
        assert(post.l3_links_l2_wf()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); reveal(WholePageTable::l3_links_l2_wf); };
        Self::map_4k_page_eof_wf_l2(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        Self::map_4k_page_eof_wf_l1(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        assert(post.disjoint_l2()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); reveal(WholePageTable::disjoint_l2); };
        Self::map_4k_page_eof_wf_mapping_4k(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        assert(post.wf_mapping_2m()) by {
            Self::map_4k_page_eof_resolve_unchanged(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
            reveal(WholePageTable::map_4k_page_eof_transition_framing); reveal(WholePageTable::wf_mapping_2m);
        };
        Self::map_4k_page_eof_user_only(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        assert(post.rwx_upper_level_entries()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); reveal(WholePageTable::rwx_upper_level_entries); };
        Self::map_4k_page_eof_table_pages_wf(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        Self::map_4k_page_eof_tables_reachable_wf(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        assert(post.wf_window_locks()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); reveal(WholePageTable::wf_window_locks); };
        assert(pre.lower.hidden_l1_tables_in_locked_windows() ==> post.lower.hidden_l1_tables_in_locked_windows()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); };
        assert(post.higher.inv()) by { reveal(WholePageTable::map_4k_page_eof_transition_framing); };
    }


    /// EOF closure of `map_4k_page`: `wf_l2`.
    proof fn map_4k_page_eof_wf_l2(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.wf_l2(),
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.wf_l2(),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::wf_l2);
    }

    /// EOF closure of `map_4k_page`: `wf_l1`.
    proof fn map_4k_page_eof_wf_l1(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.wf_l1(),
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            pre.lower.l1_rev_mp.dom().contains(target_l1_p),
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.wf_l1(),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::wf_l1);
    }

    /// EOF-only framing of `map_4k_page`: the 2M and L2 walks are unchanged, and so is every 4K walk except the target one.
    proof fn map_4k_page_eof_resolve_unchanged(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.higher.wf_l4(),
            pre.l3_links_l2_wf(),
            pre.higher.disjoint_l4(),
            pre.higher.disjoint_l3(),
            pre.wf_l2(),
            pre.disjoint_l2(),
            pre.kernel_l4_end() <= target_l4i && pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger post.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)] post.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) == pre.spec_resolve_mapping_2m_l2(l4i, l3i, l2i),
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
                #![trigger post.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)]
                post.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && (l4i, l3i, l2i, l1i) != (target_l4i, target_l3i, target_l2i, target_l1i)
                    ==> post.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) == pre.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i),
    {
        broadcast use WholePageTable::disjoint_l2_implies_resolve_l2_addr_unique_at;
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
    }

    /// EOF closure of `map_4k_page`: `wf_mapping_4k`.
    proof fn map_4k_page_eof_wf_mapping_4k(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.higher.wf_l4(),
            pre.l3_links_l2_wf(),
            pre.higher.disjoint_l4(),
            pre.higher.disjoint_l3(),
            pre.wf_l2(),
            pre.disjoint_l2(),
            pre.wf_mapping_4k(),
            pre.kernel_l4_end() <= target_l4i && pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            pre.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            target_entry.present,
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.wf_mapping_4k(),
    {
        Self::map_4k_page_eof_resolve_unchanged(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry);
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::wf_mapping_4k);
        spec_index2va_injective();
    }

    /// EOF closure of `map_4k_page`: `user_only`.
    proof fn map_4k_page_eof_user_only(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.user_only(),
            pre.lower.l1_rev_mp.dom().contains(target_l1_p),
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.user_only(),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::user_only);
    }

    /// EOF closure of `map_4k_page`: `table_pages_wf`.
    proof fn map_4k_page_eof_table_pages_wf(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr,
        target_entry: MapEntry)
        requires
            pre.table_pages_wf(),
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.table_pages_wf(),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::table_pages_wf);
    }

    /// EOF closure of `map_4k_page`: `tables_reachable_wf`.
    proof fn map_4k_page_eof_tables_reachable_wf(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index,
        target_l1_p: PageMapPtr, target_entry: MapEntry)
        requires
            pre.tables_reachable_wf(),
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            post.tables_reachable_wf(),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        reveal(WholePageTable::tables_reachable_wf);
    }

    /// EOF closure of `map_4k_page`: the non-empty chain gains the new 4K leaf and is otherwise unchanged.
    pub(super) proof fn map_4k_page_eof_nonempty_chain(pre: Self, post: Self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L1Index, target_l1_p: PageMapPtr, target_entry: MapEntry)
        requires
            pre.wf(),
            pre.kernel_l4_end() <= target_l4i && pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            pre.spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
            Self::map_4k_page_eof_transition_framing(pre, post, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry),
        ensures
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger post.spec_nonempty_l2(l4i, l3i, l2i)]
                pre.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> post.spec_nonempty_l2(l4i, l3i, l2i) == pre.spec_nonempty_l2(l4i, l3i, l2i),
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger post.spec_nonempty_2m_l2(l4i, l3i, l2i)]
                pre.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> post.spec_nonempty_2m_l2(l4i, l3i, l2i) == pre.spec_nonempty_2m_l2(l4i, l3i, l2i),
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger post.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
                pre.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && (l4i, l3i, l2i, l1i) != (target_l4i, target_l3i, target_l2i, target_l1i) ==> post.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == pre.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i),
            post.spec_nonempty_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) == Some(PageEntry { addr: target_entry.addr,
                perm: PageEntryPerm { is_io: target_entry.is_io, present: true, ps: false, write: target_entry.write, execute_disable: target_entry.execute_disable, user: true, kernel_present: true } }),
    {
        reveal(WholePageTable::map_4k_page_eof_transition_framing);
        broadcast use PageTableHigher::disjoint_l4_l3_implies_nonempty_l3_addr_unique_at;
        pre.higher.spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq(target_l4i, target_l3i);
    }
}
} // verus!
