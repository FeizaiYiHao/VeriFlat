use vstd::prelude::*;
use crate::*;

verus! {
/// Hiding the resolving L3 entry `(l4i, l3i)` of the write-held `pagetable` changes only that table: the entry becomes a placeholder that keeps its L2 address, every window under it leaves the table, and its mappings, its non-empty chain below the entry, its stale-CPU records, its table pages
/// and every other field of its record stay.
#[verifier::opaque]
pub(super) open spec fn mmap_1g_hide_l3_entry_eof_transition_framing(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index) -> bool {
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
    &&& new_h.table_stale_cpus == old_h.table_stale_cpus && new_h.kernel_l4_end == old_h.kernel_l4_end && new_h.kernel_entries == old_h.kernel_entries
    &&& new_h.cr3 == old_h.cr3 && new_h.pcid == old_h.pcid && new_h.prc_ptr == old_h.prc_ptr && new_h.pci == old_h.pci
    &&& new_h.l3_rev_mp == old_h.l3_rev_mp && new_h.l2_rev_mp == old_h.l2_rev_mp
    &&& new_c.lower.l2_tables == old_c.lower.l2_tables && new_c.lower.l1_rev_mp == old_c.lower.l1_rev_mp && new_c.lower.window_stale_cpus == old_c.lower.window_stale_cpus
    &&& new_c.page_closure() == old_c.page_closure()
    &&& new_c.mapping_4k() == old_c.mapping_4k() && new_c.mapping_2m() == old_c.mapping_2m() && new_c.mapping_1g() == old_c.mapping_1g()
    &&& new_c.lower.pt_window_locks == old_c.lower.pt_window_locks.remove_keys(old_c.lower.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i && spec_v2l3index(w.va) == l3i))
    &&& old_c.lower.hidden_l1_tables_in_locked_windows() ==> new_c.lower.hidden_l1_tables_in_locked_windows()
    &&& forall|i4: L4Index| #![trigger new_c.spec_resolve_mapping_l4(i4)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) ==> new_c.spec_resolve_mapping_l4(i4) == old_c.spec_resolve_mapping_l4(i4)
    &&& forall|i4: L4Index| #![trigger new_c.spec_nonempty_l4(i4)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) ==> new_c.spec_nonempty_l4(i4) == old_c.spec_nonempty_l4(i4)
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_resolve_mapping_l3(i4, i3)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && (i4, i3) != (l4i, l3i) ==> new_c.spec_resolve_mapping_l3(i4, i3) == old_c.spec_resolve_mapping_l3(i4, i3)
    &&& new_c.spec_resolve_mapping_l3(l4i, l3i) is None
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_l3(i4, i3)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && (i4, i3) != (l4i, l3i) ==> new_c.spec_nonempty_l3(i4, i3) == old_c.spec_nonempty_l3(i4, i3)
    &&& new_c.spec_nonempty_l3(l4i, l3i) == Some(PageEntry { addr: old_c.spec_resolve_mapping_l3(l4i, l3i)->0.addr,
            perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: true } })
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_resolve_mapping_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) && (i4, i3) != (l4i, l3i) ==> new_c.spec_resolve_mapping_l2(i4, i3, i2) == old_c.spec_resolve_mapping_l2(i4, i3, i2)
    &&& forall|i2: L2Index| #![trigger new_c.spec_resolve_mapping_l2(l4i, l3i, i2)] pei_valid(i2) ==> new_c.spec_resolve_mapping_l2(l4i, l3i, i2) is None
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_resolve_mapping_1g_l3(i4, i3)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_resolve_mapping_1g_l3(i4, i3) == old_c.spec_resolve_mapping_1g_l3(i4, i3)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_resolve_mapping_2m_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_resolve_mapping_2m_l2(i4, i3, i2) == old_c.spec_resolve_mapping_2m_l2(i4, i3, i2)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, i1: L1Index| #![trigger new_c.spec_resolve_mapping_4k_l1(i4, i3, i2, i1)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) && pei_valid(i1) ==> new_c.spec_resolve_mapping_4k_l1(i4, i3, i2, i1) == old_c.spec_resolve_mapping_4k_l1(i4, i3, i2, i1)
    &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_1g_l3(i4, i3)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_nonempty_1g_l3(i4, i3) == old_c.spec_nonempty_1g_l3(i4, i3)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_l2(i4, i3, i2) == old_c.spec_nonempty_l2(i4, i3, i2)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_2m_l2(i4, i3, i2)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_2m_l2(i4, i3, i2) == old_c.spec_nonempty_2m_l2(i4, i3, i2)
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, i1: L1Index| #![trigger new_c.spec_nonempty_4k_l1(i4, i3, i2, i1)]
        old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) && pei_valid(i1) ==> new_c.spec_nonempty_4k_l1(i4, i3, i2, i1) == old_c.spec_nonempty_4k_l1(i4, i3, i2, i1)
}

/// Every page record still names a non-empty leaf of the table: the hide changes no mapping.
proof fn mmap_1g_hide_l3_entry_eof_page_mappings(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        pre.inv(),
        mmap_1g_hide_l3_entry_eof_transition_framing(pre, post, pagetable, l4i, l3i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i) is Some,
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
    ensures page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(mmap_1g_hide_l3_entry_eof_transition_framing);
    pre.default_pagetable_wf_at(pagetable);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
    reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf);
}

/// A translation cached under the hidden entry is covered by the table record, which lists every CPU stale.
proof fn mmap_1g_hide_l3_entry_eof_cpu_tlb(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        pre.inv(),
        mmap_1g_hide_l3_entry_eof_transition_framing(pre, post, pagetable, l4i, l3i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i) is Some,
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
    ensures cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(mmap_1g_hide_l3_entry_eof_transition_framing);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip; reveal(cpu_tlb_wf);
}

/// The PCI function arrays and the I/O leaves they name are unchanged by the hide.
proof fn mmap_1g_hide_l3_entry_eof_pagetable_pci_mappings(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        pre.inv(),
        mmap_1g_hide_l3_entry_eof_transition_framing(pre, post, pagetable, l4i, l3i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i,
        pei_valid(l4i),
        pei_valid(l3i),
    ensures pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    reveal(mmap_1g_hide_l3_entry_eof_transition_framing);
    reveal(pagetable_pci_mappings_wf); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
}

/// The invariant survives hiding the resolving L3 entry `(l4i, l3i)` of the write-held `pagetable` while every CPU is listed stale for the whole table: a directory entry cached under the entry is covered by the table record, no mapping changes, and every other entry resolves as before.
pub(super) proof fn mmap_1g_hide_l3_entry_eof(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        pre.inv(),
        mmap_1g_hide_l3_entry_eof_transition_framing(pre, post, pagetable, l4i, l3i),
        pre.pt_mp.dom().contains(pagetable),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i) is Some,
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
    reveal(mmap_1g_hide_l3_entry_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { mmap_1g_hide_l3_entry_eof_pagetable_pci_mappings(pre, post, pagetable, l4i, l3i); };
        assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
        assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { mmap_1g_hide_l3_entry_eof_page_mappings(pre, post, pagetable, l4i, l3i); };
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_pagetable_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); mmap_1g_hide_l3_entry_eof_cpu_tlb(pre, post, pagetable, l4i, l3i);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); reveal(cpu_structure_cache_wf);
    };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by {
        reveal(mmap_1g_hide_l3_entry_eof_transition_framing); pagetable_pci_and_proc_ptr_unchanged_implies_pci_function_ownership_wf_preserved(post.irt.view(), post.prc_mp, pre.pt_mp, post.pt_mp);
    };
}

/// The hide's transition facts, restated against `entry`, the state before the table's stale-CPU update: that update changes only `table_stale_cpus` of the table record, so every
/// walk and window of the table relates `entry` to `post` as the summary relates `pre` to `post`.
pub(super) proof fn mmap_1g_hide_l3_entry_eof_framing_implies_entry_relative_table(entry: KernelK, pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        mmap_1g_hide_l3_entry_eof_transition_framing(pre, post, pagetable, l4i, l3i),
        pre.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry.pt_mp.spec_index(pagetable).view().higher }),
        pre.pt_lower.view() == entry.pt_lower.view(),
    ensures
        ({
            let old_c = whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable);
            let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
            &&& new_c.page_closure() == old_c.page_closure()
            &&& new_c.mapping_4k() == old_c.mapping_4k() && new_c.mapping_2m() == old_c.mapping_2m() && new_c.mapping_1g() == old_c.mapping_1g()
            &&& new_c.lower.pt_window_locks == old_c.lower.pt_window_locks.remove_keys(old_c.lower.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i && spec_v2l3index(w.va) == l3i))
            &&& new_c.lower.window_stale_cpus == old_c.lower.window_stale_cpus && new_c.lower.l2_tables == old_c.lower.l2_tables && new_c.lower.l1_rev_mp == old_c.lower.l1_rev_mp
            &&& old_c.lower.hidden_l1_tables_in_locked_windows() ==> new_c.lower.hidden_l1_tables_in_locked_windows()
            &&& forall|i4: L4Index| #![trigger new_c.spec_resolve_mapping_l4(i4)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) ==> new_c.spec_resolve_mapping_l4(i4) == old_c.spec_resolve_mapping_l4(i4)
            &&& forall|i4: L4Index| #![trigger new_c.spec_nonempty_l4(i4)] old_c.kernel_l4_end() <= i4 && pei_valid(i4) ==> new_c.spec_nonempty_l4(i4) == old_c.spec_nonempty_l4(i4)
            &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_resolve_mapping_l3(i4, i3)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && (i4, i3) != (l4i, l3i) ==> new_c.spec_resolve_mapping_l3(i4, i3) == old_c.spec_resolve_mapping_l3(i4, i3)
            &&& new_c.spec_resolve_mapping_l3(l4i, l3i) is None
            &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_l3(i4, i3)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && (i4, i3) != (l4i, l3i) ==> new_c.spec_nonempty_l3(i4, i3) == old_c.spec_nonempty_l3(i4, i3)
            &&& new_c.spec_nonempty_l3(l4i, l3i) == Some(PageEntry { addr: old_c.spec_resolve_mapping_l3(l4i, l3i)->0.addr,
                    perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: true } })
            &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_nonempty_1g_l3(i4, i3)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_nonempty_1g_l3(i4, i3) == old_c.spec_nonempty_1g_l3(i4, i3)
            &&& forall|i4: L4Index, i3: L3Index| #![trigger new_c.spec_resolve_mapping_1g_l3(i4, i3)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) ==> new_c.spec_resolve_mapping_1g_l3(i4, i3) == old_c.spec_resolve_mapping_1g_l3(i4, i3)
            &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_l2(i4, i3, i2)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_l2(i4, i3, i2) == old_c.spec_nonempty_l2(i4, i3, i2)
            &&& forall|i4: L4Index, i3: L3Index, i2: L2Index| #![trigger new_c.spec_nonempty_2m_l2(i4, i3, i2)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) ==> new_c.spec_nonempty_2m_l2(i4, i3, i2) == old_c.spec_nonempty_2m_l2(i4, i3, i2)
            &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, i1: L1Index| #![trigger new_c.spec_nonempty_4k_l1(i4, i3, i2, i1)]
                old_c.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2) && pei_valid(i1) ==> new_c.spec_nonempty_4k_l1(i4, i3, i2, i1) == old_c.spec_nonempty_4k_l1(i4, i3, i2, i1)
        }),
{
    reveal(mmap_1g_hide_l3_entry_eof_transition_framing);
}
} // verus!
