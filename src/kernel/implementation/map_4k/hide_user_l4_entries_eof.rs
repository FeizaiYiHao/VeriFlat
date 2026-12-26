use vstd::prelude::*;
use crate::*;

verus! {
/// Hiding the resolving user L4 entry `l4i` of the write-held `pagetable` changes only that table: the entry becomes a
/// placeholder that keeps its L3 address, every mapping and window under `l4i` leaves the table, and its non-empty chain, its
/// stale-CPU records, its table pages and every other field of its record stay.
#[verifier::opaque]
pub open spec fn hide_user_l4_entry_eof_transition_framing(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index) -> bool {
    let old_h = pre.pt_mp.spec_index(pagetable).view().higher;
    let new_h = post.pt_mp.spec_index(pagetable).view().higher;
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, pagetable)
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).view().higher.cr3 == pre.pt_mp.spec_index(p).view().higher.cr3
        && post.pt_mp.spec_index(p).view().higher.pcid == pre.pt_mp.spec_index(p).view().higher.pcid && post.pt_mp.spec_index(p).view().higher.prc_ptr == pre.pt_mp.spec_index(p).view().higher.prc_ptr
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable))
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
        pre.pt_mp.dom().contains(p) && p != pagetable ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p)
    &&& post.pt_mp.lock_id_by_key(pagetable) == pre.pt_mp.lock_id_by_key(pagetable)
    &&& post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread()
    &&& post.pt_mp.spec_index(pagetable).being_killed() == pre.pt_mp.spec_index(pagetable).being_killed()
    &&& new_h.table_stale_cpus == old_h.table_stale_cpus && new_h.pci == old_h.pci && new_h.kernel_l4_end == old_h.kernel_l4_end && new_h.kernel_entries == old_h.kernel_entries
    &&& new_h.cr3 == old_h.cr3 && new_h.pcid == old_h.pcid && new_h.prc_ptr == old_h.prc_ptr
    &&& new_h.l3_tables == old_h.l3_tables && new_h.l3_rev_mp == old_h.l3_rev_mp && new_h.l2_rev_mp == old_h.l2_rev_mp
    &&& new_c.lower.l2_tables == old_c.lower.l2_tables && new_c.lower.l1_rev_mp == old_c.lower.l1_rev_mp && new_c.lower.window_stale_cpus == old_c.lower.window_stale_cpus
    &&& new_c.page_closure() == old_c.page_closure()
    &&& new_c.mapping_4k() == old_c.mapping_4k().remove_keys(old_c.mapping_4k().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& new_c.mapping_2m() == old_c.mapping_2m().remove_keys(old_c.mapping_2m().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& new_c.mapping_1g() == old_c.mapping_1g().remove_keys(old_c.mapping_1g().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& new_c.lower.pt_window_locks == old_c.lower.pt_window_locks.remove_keys(old_c.lower.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i))
    &&& new_c.spec_resolve_mapping_l4(l4i) is None
    &&& forall|i4: L4Index| #![trigger new_c.spec_resolve_mapping_l4(i4)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && i4 != l4i ==> new_c.spec_resolve_mapping_l4(i4) == old_c.spec_resolve_mapping_l4(i4)
    &&& forall|i4: L4Index| #![trigger new_c.spec_nonempty_l4(i4)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) && i4 != l4i ==> new_c.spec_nonempty_l4(i4) == old_c.spec_nonempty_l4(i4)
    &&& new_c.spec_nonempty_l4(l4i) == Some(PageEntry { addr: old_c.spec_nonempty_l4(l4i)->0.addr,
            perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: true } })
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_l3(i4, i3)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_nonempty_l3(i4, i3) == old_c.spec_nonempty_l3(i4, i3)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_l2(i4, i3, i2) == old_c.spec_nonempty_l2(i4, i3, i2)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, i1: L1Index| #![trigger new_c.spec_nonempty_4k_l1(i4, i3, i2, i1)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) && pei_valid(i1) ==> new_c.spec_nonempty_4k_l1(i4, i3, i2, i1) == old_c.spec_nonempty_4k_l1(i4, i3, i2, i1)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_2m_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_2m_l2(i4, i3, i2) == old_c.spec_nonempty_2m_l2(i4, i3, i2)
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_1g_l3(i4, i3)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_nonempty_1g_l3(i4, i3) == old_c.spec_nonempty_1g_l3(i4, i3)
}

/// Every page record still names a non-empty leaf of the table with its frame: the hide removes mappings only under `l4i`.
proof fn hide_user_l4_entry_eof_page_mappings(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index)
    requires
        pre.inv(),
        hide_user_l4_entry_eof_transition_framing(pre, post, pagetable, l4i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is Some,
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
    ensures page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(hide_user_l4_entry_eof_transition_framing);
    pre.default_pagetable_wf_at(pagetable);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
    reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf);
}

/// The PCI mapping records still hold: the hide removes mappings only under `l4i`, keeps every non-empty entry, and the table
/// lists every CPU stale.
proof fn hide_user_l4_entry_eof_pci_mappings(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index)
    requires
        pre.inv(),
        hide_user_l4_entry_eof_transition_framing(pre, post, pagetable, l4i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is Some,
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
    ensures pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    reveal(hide_user_l4_entry_eof_transition_framing); reveal(pagetable_pci_mappings_wf);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
}

/// A translation cached under `l4i` is covered by the table record, which lists every CPU stale.
proof fn hide_user_l4_entry_eof_cpu_tlb(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index)
    requires
        pre.inv(),
        hide_user_l4_entry_eof_transition_framing(pre, post, pagetable, l4i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is Some,
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
    ensures cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(hide_user_l4_entry_eof_transition_framing);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip; reveal(cpu_tlb_wf);
}

/// The invariant survives hiding user L4 entry `l4i` of the write-held `pagetable` while every CPU is listed stale for the
/// whole table: a translation or directory entry cached under `l4i` is covered by the table record, every page record still
/// names a non-empty leaf, and every other entry resolves as before.
pub(super) proof fn hide_user_l4_entry_eof(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index)
    requires
        pre.inv(),
        hide_user_l4_entry_eof_transition_framing(pre, post, pagetable, l4i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is Some,
        pre.pt_mp.spec_index(pagetable).locking_thread() is Write,
        pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp),
    ensures post.inv(),
{
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { hide_user_l4_entry_eof_pci_mappings(pre, post, pagetable, l4i); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by {
        reveal(hide_user_l4_entry_eof_transition_framing); pagetable_pci_and_proc_ptr_unchanged_implies_pci_function_ownership_wf_preserved(post.irt.view(), post.prc_mp, pre.pt_mp, post.pt_mp);
    };
    reveal(hide_user_l4_entry_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
        assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { hide_user_l4_entry_eof_page_mappings(pre, post, pagetable, l4i); };
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); hide_user_l4_entry_eof_cpu_tlb(pre, post, pagetable, l4i);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); reveal(cpu_structure_cache_wf);
    };
}

/// Once no user L4 entry of `pagetable` resolves, the table maps nothing and records no window.
pub proof fn hide_user_l4_entries_eof(post: KernelK, pagetable: RwLockPageTableRoot)
    requires
        post.inv(),
        post.pt_mp.dom().contains(pagetable),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).no_user_l4_entry_resolves(),
    ensures
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
{
    pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
    reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g); reveal(WholePageTable::wf_window_locks);
}
}
