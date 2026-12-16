use vstd::prelude::*;
verus! {
use crate::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};

/// S of `KernelK::update_pci_entry`: only the PCI function array of page table `root` and the root table moved; the table's lock
/// state, ghost slot, the rest of its big-lock payload, every window half, and every other table stay.
/// `update_pci_entry_eof_tables_unchanged` derives that the table's mappings, non-empty leaves, root resolution, pages, and window
/// holders stay; `update_pci_entry_eof_owner_update` states the root-table change.
#[verifier::opaque]
pub open spec fn update_pci_entry_eof_transition_framing(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate) -> bool {
    let before = pre.pt_mp.spec_index(root);
    let after = post.pt_mp.spec_index(root);
    &&& post == (KernelK { irt: post.irt, pt_mp: post.pt_mp, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& forall|r: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(r)]
        pre.pt_mp.dom().contains(r) ==> {
            &&& post.pt_mp.spec_index(r).view().higher == (PageTableHigher { pci: post.pt_mp.spec_index(r).view().higher.pci, ..pre.pt_mp.spec_index(r).view().higher })
            &&& r != root ==> post.pt_mp.spec_index(r).view().higher.pci.view() == pre.pt_mp.spec_index(r).view().higher.pci.view()
        }
    &&& after.is_init()
    &&& after.locking_thread() == before.locking_thread()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.being_killed() == before.being_killed()
    &&& after.killer_info() == before.killer_info()
    &&& after.control() == before.control()
    &&& after.view().higher == (PageTableHigher { pci: after.view().higher.pci, ..before.view().higher })
    &&& after.view().lower_backup == before.view().lower_backup
    &&& after.view().higher.pci.view() == pci_entry_update_view(before.view().higher.pci, index, update)
}

/// The tables of `KernelK::update_pci_entry`: no walk reads the PCI function array, so page table `root` keeps its mappings,
/// non-empty leaves, root resolution, pages, and window holders, and every other table stays.
pub(super) proof fn update_pci_entry_eof_tables_unchanged(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires update_pci_entry_eof_transition_framing(pre, post, root, index, update),
    ensures
        ({
            let before_table = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
            let after_table = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
            &&& after_table.kernel_l4_end() == before_table.kernel_l4_end()
            &&& after_table.mapping_4k() == before_table.mapping_4k()
            &&& after_table.mapping_2m() == before_table.mapping_2m()
            &&& after_table.mapping_1g() == before_table.mapping_1g()
            &&& after_table.page_closure() == before_table.page_closure()
            &&& after_table.leaves_present() == before_table.leaves_present()
            &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId|
                #![trigger after_table.window_locked_by_thread(l4i, l3i, l2i, thread_id)]
                #![trigger before_table.window_locked_by_thread(l4i, l3i, l2i, thread_id)]
                before_table.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
                    ==> after_table.window_locked_by_thread(l4i, l3i, l2i, thread_id) == before_table.window_locked_by_thread(l4i, l3i, l2i, thread_id)
            &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger after_table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
                after_table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == before_table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)
            &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger after_table.spec_nonempty_2m_l2(l4i, l3i, l2i)] after_table.spec_nonempty_2m_l2(l4i, l3i, l2i) == before_table.spec_nonempty_2m_l2(l4i, l3i, l2i)
            &&& forall|l4i: L4Index, l3i: L3Index| #![trigger after_table.spec_nonempty_1g_l3(l4i, l3i)] after_table.spec_nonempty_1g_l3(l4i, l3i) == before_table.spec_nonempty_1g_l3(l4i, l3i)
            &&& forall|l4i: L4Index| #![trigger after_table.spec_resolve_mapping_l4(l4i)] after_table.spec_resolve_mapping_l4(l4i) == before_table.spec_resolve_mapping_l4(l4i)
            &&& forall|pagetable_ptr: RwLockPageTableRoot|
                #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr)]
                pre.pt_mp.dom().contains(pagetable_ptr) && pagetable_ptr != root ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr)
        }),
{
    reveal(update_pci_entry_eof_transition_framing);
}

/// The root-table change of `KernelK::update_pci_entry`: only the owner of the updated function moved, to the table's process for
/// a `Claim` and to none for a `Release`; every context entry stays.
#[verifier::opaque]
pub open spec fn update_pci_entry_eof_owner_update(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate) -> bool {
    let before = pre.pt_mp.spec_index(root);
    let bdf = pci_entry_update_bdf(before.view().higher.pci, index, update);
    let owner = if update is Claim { Some(before.view().higher.prc_ptr) } else { None };
    &&& post.irt.view().table_base() == pre.irt.view().table_base()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.irt.view().iommu_dids() == pre.irt.view().iommu_dids()
    &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
    &&& forall|b: usize, d: usize, f: usize| #![trigger post.irt.view().spec_index_owner(b, d, f)] #![trigger post.irt.view().spec_index_iommu_root(b, d, f)]
        #![trigger post.irt.view().spec_index_iommu_did(b, d, f)] pci_bdf_valid(b, d, f) ==> {
        &&& post.irt.view().spec_index_owner(b, d, f) == if (b, d, f) == bdf { owner } else { pre.irt.view().spec_index_owner(b, d, f) }
        &&& post.irt.view().spec_index_iommu_root(b, d, f) == pre.irt.view().spec_index_iommu_root(b, d, f)
        &&& post.irt.view().spec_index_iommu_did(b, d, f) == pre.irt.view().spec_index_iommu_did(b, d, f)
    }
}

/// EOF closure of `KernelK::update_pci_entry` for the big-lock payload: only the PCI function array changed, and it stays well
/// formed.
proof fn update_pci_entry_eof_higher_inv(pre: PageTableHigher, post: PageTableHigher)
    requires
        pre.inv(),
        post == (PageTableHigher { pci: post.pci, ..pre }),
        post.pci.wf(),
    ensures
        post.inv(),
{
    update_pci_entry_eof_entries(pre, post);
    assert(post.wf_l4()) by { update_pci_entry_eof_entries(pre, post); reveal(PageTableHigher::wf_l4); };
    assert(post.wf_l3()) by { reveal(PageTableHigher::wf_l3); };
    assert(post.disjoint_l4()) by { reveal(PageTableHigher::disjoint_l4); };
    assert(post.disjoint_l3()) by { reveal(PageTableHigher::disjoint_l3); };
    assert(post.wf_mapping_1g()) by { reveal(PageTableHigher::wf_mapping_1g); };
    assert(post.user_only()) by { reveal(PageTableHigher::user_only); };
    assert(post.rwx_upper_level_entries()) by { reveal(PageTableHigher::rwx_upper_level_entries); };
    assert(post.table_pages_wf()) by { reveal(PageTableHigher::table_pages_wf); };
    assert(post.tables_reachable_wf()) by { reveal(PageTableHigher::tables_reachable_wf); };
    assert(post.kernel_entries_wf()) by { reveal(PageTableHigher::kernel_entries_wf); };
}

/// EOF closure of `KernelK::update_pci_entry` for the L4 entries and the root and 1G walks, which do not read the PCI function
/// array: each reads as before.
proof fn update_pci_entry_eof_entries(pre: PageTableHigher, post: PageTableHigher)
    requires
        post == (PageTableHigher { pci: post.pci, ..pre }),
    ensures
        forall|i: L4Index| #![trigger post.l4_entry(i)] post.l4_entry(i) == pre.l4_entry(i),
        forall|l4i: L4Index| #![trigger post.spec_nonempty_l4(l4i)] post.spec_nonempty_l4(l4i) == pre.spec_nonempty_l4(l4i),
        forall|l4i: L4Index, l3i: L3Index| #![trigger post.spec_resolve_mapping_1g_l3(l4i, l3i)]
            post.spec_resolve_mapping_1g_l3(l4i, l3i) == pre.spec_resolve_mapping_1g_l3(l4i, l3i),
{}

/// EOF closure of `KernelK::update_pci_entry` for the table itself: no table invariant other than the payload's reads the PCI
/// function array.
proof fn update_pci_entry_eof_table_wf(pre: WholePageTable, post: WholePageTable)
    requires
        pre.wf(),
        post.higher == (PageTableHigher { pci: post.higher.pci, ..pre.higher }),
        post.higher.pci.wf(),
        post.lower == pre.lower,
    ensures
        post.higher.inv(),
        post.wf(),
{
    update_pci_entry_eof_higher_inv(pre.higher, post.higher);
    assert(post.tables_reachable_wf()) by { reveal(WholePageTable::tables_reachable_wf); };
    assert(post.l3_links_l2_wf()) by { reveal(WholePageTable::l3_links_l2_wf); };
    assert(post.wf_l2()) by { reveal(WholePageTable::wf_l2); };
    assert(post.wf_l1()) by { reveal(WholePageTable::wf_l1); };
    assert(post.disjoint_l2()) by { reveal(WholePageTable::disjoint_l2); };
    assert(post.wf_mapping_4k()) by { update_pci_entry_eof_resolve_4k(pre, post); reveal(WholePageTable::wf_mapping_4k); };
    update_pci_entry_eof_resolve_2m(pre, post);
    assert(post.wf_mapping_2m()) by { reveal(WholePageTable::wf_mapping_2m); };
    assert(post.user_only()) by { reveal(WholePageTable::user_only); };
    assert(post.rwx_upper_level_entries()) by { reveal(WholePageTable::rwx_upper_level_entries); };
    assert(post.table_pages_wf()) by { reveal(WholePageTable::table_pages_wf); };
    assert(post.wf_window_locks()) by { reveal(WholePageTable::wf_window_locks); };
}

/// EOF closure of `KernelK::update_pci_entry` for the 4K walks, which do not read the PCI function array: each resolves as
/// before.
proof fn update_pci_entry_eof_resolve_4k(pre: WholePageTable, post: WholePageTable)
    requires
        post.higher == (PageTableHigher { pci: post.higher.pci, ..pre.higher }),
        post.lower == pre.lower,
    ensures
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger post.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)]
            post.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) == pre.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i),
{}

/// EOF closure of `KernelK::update_pci_entry` for the 2M walks, which do not read the PCI function array: each resolves as
/// before.
proof fn update_pci_entry_eof_resolve_2m(pre: WholePageTable, post: WholePageTable)
    requires
        post.higher == (PageTableHigher { pci: post.higher.pci, ..pre.higher }),
        post.lower == pre.lower,
    ensures
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger post.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)]
            post.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) == pre.spec_resolve_mapping_2m_l2(l4i, l3i, l2i),
{}

/// EOF closure of `KernelK::update_pci_entry` for the PCI mapping records: no leaf moved, a claimed entry records no mapping, and a
/// released entry recorded none or the table maps nothing.
proof fn update_pci_entry_eof_pci_mappings(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        post.irt.inv(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
        update is Claim ==> {
            let process = pre.prc_mp.spec_index(pre.pt_mp.spec_index(root).view().higher.prc_ptr).view();
            &&& !(process.state.view() is TablesEmptied)
            &&& !(process.state.view() is Zombie)
        },
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used,
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            || whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k().dom() == Set::<VAddr>::empty()
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m().dom() == Set::<VAddr>::empty(),
        update matches PciEntryUpdate::Claim { bus, device, function } ==> !pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains((bus, device, function)),
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        update is Release ==> (forall|l4i: L4Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i) is None)
            || pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows()
            && forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    broadcast use update_pci_entry_eof_released_table_4k_leaf_function_held, update_pci_entry_eof_released_table_2m_leaf_function_held,
        update_pci_entry_eof_present_4k_leaf_function_held, update_pci_entry_eof_present_2m_leaf_function_held;
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    reveal(update_pci_entry_eof_transition_framing);
    pagetable_objects_wf_at(pre.pt_mp, root);
    if update is Release {
        let pci = pre.pt_mp.spec_index(root).view().higher.pci;
        pci.wf_entry_at(index);
        pci.wf_function_at(pci.spec_entry(index).bdf);
    }
    reveal(pagetable_pci_mappings_wf);
}

/// EOF closure of `KernelK::update_pci_entry` at the present IO 4K leaf `va` of the table `root`: the array held its function.
broadcast proof fn update_pci_entry_eof_present_4k_leaf_function_held(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate, va: VAddr)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
    ensures
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root).mapping_4k().dom().contains(va), update_pci_entry_eof_transition_framing(pre, post, root, index, update)]
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k().dom().contains(va) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k()[va].is_io
            ==> pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains(pci_bar_function_of_page(pre.pci_bars.view(), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k()[va].addr)->0),
{ pre.default_pagetable_wf_at(root); pagetable_pci_mappings_wf_present_4k_at(pre.pci_bars.view(), pre.pt_mp, pre.pt_lower.view(), root, va); }

/// EOF closure of `KernelK::update_pci_entry` at the present IO 2M leaf `va` of the table `root`: the array held its function.
broadcast proof fn update_pci_entry_eof_present_2m_leaf_function_held(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate, va: VAddr)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
    ensures
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root).mapping_2m().dom().contains(va), update_pci_entry_eof_transition_framing(pre, post, root, index, update)]
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m().dom().contains(va) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m()[va].is_io
            ==> pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains(pci_bar_function_of_page(pre.pci_bars.view(), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m()[va].addr)->0),
{ pre.default_pagetable_wf_at(root); pagetable_pci_mappings_wf_present_2m_at(pre.pci_bars.view(), pre.pt_mp, pre.pt_lower.view(), root, va); }

/// EOF closure of a `Release` by `KernelK::update_pci_entry` at the non-empty IO 4K leaf `(l4i, l3i, l2i, l1i)` of the table `root`: when
/// its L3 path resolves or the table lists a cpu stale, its function stays in the array. A leaf of the released function would be
/// recorded under it (the table has no resolving root, or every such leaf resolves and the entry records no mapping).
broadcast proof fn update_pci_entry_eof_released_table_4k_leaf_function_held(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate,
    l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index)
    requires
        update is Release,
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used,
        pre.pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        (forall|l4i: L4Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i) is None)
            || pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows()
            && forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i), update_pci_entry_eof_transition_framing(pre, post, root, index, update)]
        ({
            let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
            new_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
                && new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
                && (new_c.spec_resolve_mapping_l3(l4i, l3i) is Some || new_c.higher.table_stale_cpus.view() != Set::<CpuId>::empty())
                ==> new_c.higher.pci.view().dom().contains(pci_bar_function_of_page(post.pci_bars.view(), new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr)->0)
        }),
{
    let pci = pre.pt_mp.spec_index(root).view().higher.pci;
    let f = pci.spec_entry(index).bdf;
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let bars = pre.pci_bars.view();
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    reveal(update_pci_entry_eof_transition_framing);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pci.wf_entry_at(index);
    pci.wf_function_at(f);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    if new_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
        && new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io && (new_c.spec_resolve_mapping_l3(l4i, l3i) is Some || new_c.higher.table_stale_cpus.view() != Set::<CpuId>::empty()) {
        pagetable_pci_mappings_wf_nonempty_4k_function_at(bars, pre.pt_mp, pre.pt_lower.view(), root, l4i, l3i, l2i, l1i);
        if pci_bar_function_of_page(bars, old_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr)->0 == f {
            update_pci_entry_eof_released_leaf_in_mapping(pre, root, l4i, l3i, l2i);
            old_c.wf_mapping_4k_at(l4i, l3i, l2i, l1i);
            pre.default_pagetable_wf_at(root); pagetable_pci_mappings_wf_present_4k_at(bars, pre.pt_mp, pre.pt_lower.view(), root, spec_index2va((l4i, l3i, l2i, l1i)));
        }
    }
}

/// EOF closure of a `Release` by `KernelK::update_pci_entry` at the non-empty IO 2M leaf `(l4i, l3i, l2i)` of the table `root`: when
/// its L3 path resolves or the table lists a cpu stale, its function stays in the array. A leaf of the released function would be
/// recorded under it (the table has no resolving root, or every such leaf resolves and the entry records no mapping).
broadcast proof fn update_pci_entry_eof_released_table_2m_leaf_function_held(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate,
    l4i: L4Index, l3i: L3Index, l2i: L2Index)
    requires
        update is Release,
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used,
        pre.pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        (forall|l4i: L4Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i) is None)
            || pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows()
            && forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root).spec_nonempty_2m_l2(l4i, l3i, l2i), update_pci_entry_eof_transition_framing(pre, post, root, index, update)]
        ({
            let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
            new_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some
                && new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
                && (new_c.spec_resolve_mapping_l3(l4i, l3i) is Some || new_c.higher.table_stale_cpus.view() != Set::<CpuId>::empty())
                ==> new_c.higher.pci.view().dom().contains(pci_bar_function_of_page(post.pci_bars.view(), new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr)->0)
        }),
{
    let pci = pre.pt_mp.spec_index(root).view().higher.pci;
    let f = pci.spec_entry(index).bdf;
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let bars = pre.pci_bars.view();
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    reveal(update_pci_entry_eof_transition_framing);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pci.wf_entry_at(index);
    pci.wf_function_at(f);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    if new_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some
        && new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io && (new_c.spec_resolve_mapping_l3(l4i, l3i) is Some || new_c.higher.table_stale_cpus.view() != Set::<CpuId>::empty()) {
        pagetable_pci_mappings_wf_nonempty_2m_function_at(bars, pre.pt_mp, pre.pt_lower.view(), root, l4i, l3i, l2i);
        if pci_bar_function_of_page(bars, old_c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr)->0 == f {
            update_pci_entry_eof_released_leaf_in_mapping(pre, root, l4i, l3i, l2i);
            old_c.wf_mapping_2m_at(l4i, l3i, l2i);
            pre.default_pagetable_wf_at(root); pagetable_pci_mappings_wf_present_2m_at(bars, pre.pt_mp, pre.pt_lower.view(), root, spec_index2va((l4i, l3i, l2i, 0)));
        }
    }
}

/// EOF closure of `KernelK::update_pci_entry` at the window `(l4i, l3i, l2i)` of the released table: a window under a resolving L3
/// path, when no L2 entry is locked and every hidden L1 page sits in a locked window, links its L1 page with a present non-huge entry,
/// so its non-empty 4K leaves resolve; and its non-empty 2M leaf resolves.
proof fn update_pci_entry_eof_released_leaf_in_mapping(pre: KernelK, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l3(l4i, l3i) is Some,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures
        forall|l1i: L1Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)]
            pei_valid(l1i)
                ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_2m_l2(l4i, l3i, l2i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_nonempty_2m_l2(l4i, l3i, l2i),
{
    let c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    c.higher.wf_l4_at(l4i);
    c.l3_links_l2_wf_at(c.spec_resolve_mapping_l4(l4i)->0.addr, l3i);
    c.wf_l2_at(c.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i);
}

/// The page records of the page tables close after the transition.
proof fn update_pci_entry_eof_page_tables_page_mappings(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        post.irt.inv(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
    ensures page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(update_pci_entry_eof_transition_framing);
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    update_pci_entry_eof_table_wf(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root), whole_pagetable(post.pt_mp, post.pt_lower.view(), root));
    reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf);
}

/// The CPU TLBs stay covered by the page tables after the transition.
proof fn update_pci_entry_eof_page_tables_cpu_tlb(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        post.irt.inv(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
    ensures cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(update_pci_entry_eof_transition_framing);
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    update_pci_entry_eof_table_wf(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root), whole_pagetable(post.pt_mp, post.pt_lower.view(), root));
    reveal(cpu_tlb_wf);
}

/// The paging-structure caches stay covered by the page tables after the transition.
proof fn update_pci_entry_eof_page_tables_structure_cache(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        post.irt.inv(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
    ensures cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(update_pci_entry_eof_transition_framing);
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    update_pci_entry_eof_table_wf(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root), whole_pagetable(post.pt_mp, post.pt_lower.view(), root));
    reveal(cpu_structure_cache_wf);
}

/// EOF closure of `KernelK::update_pci_entry` for the page-table invariants: no leaf, non-empty entry, table page, or process link
/// moved, and the array of a process whose tables were emptied stays empty.
proof fn update_pci_entry_eof_page_tables(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        post.irt.inv(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
        update is Claim ==> {
            let process = pre.prc_mp.spec_index(pre.pt_mp.spec_index(root).view().higher.prc_ptr).view();
            &&& !(process.state.view() is TablesEmptied)
            &&& !(process.state.view() is Zombie)
        },
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used,
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            || whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k().dom() == Set::<VAddr>::empty()
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m().dom() == Set::<VAddr>::empty(),
        update matches PciEntryUpdate::Claim { bus, device, function } ==> !pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains((bus, device, function)),
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        update is Release ==> (forall|l4i: L4Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i) is None)
            || pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows()
            && forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures
        post.subsystems_inv(),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    update_pci_entry_eof_tables_unchanged(pre, post, root, index, update);
    reveal(update_pci_entry_eof_transition_framing);
    pagetable_objects_wf_at(pre.pt_mp, root);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), root);
    update_pci_entry_eof_table_wf(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root), whole_pagetable(post.pt_mp, post.pt_lower.view(), root));
    assert(pagetable_objects_wf(post.pt_mp)) by { lock_op_implies_pagetable_objects_wf_preserved_forall(); };
    assert(post.default_pagetable_wf()) by { reveal(KernelK::default_pagetable_wf); };
    assert(pagetable_lower_wf(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_lower_wf); };
    assert(pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_window_holders_hold_pagetable); };
    assert(pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_lower_backup_wf); };
    assert(pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_leaves_only_when_locked); };
    assert(pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_l1_only_when_locked); };
    assert(pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_window_stale_cpus_only_when_locked); };
    assert(pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp)) by { reveal(pagetable_table_stale_cpus_only_when_wlocked); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { update_pci_entry_eof_page_tables_page_mappings(pre, post, root, index, update); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { update_pci_entry_eof_pci_mappings(pre, post, root, index, update); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(pagetable_pages_wf); };
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        reveal(process_emptied_tables_wf); reveal(process_pagetable_wf);
    };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { update_pci_entry_eof_page_tables_cpu_tlb(pre, post, root, index, update); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { update_pci_entry_eof_page_tables_structure_cache(pre, post, root, index, update); };
}

/// A function of the array of a page table whose process has no IOMMU table is detached: a present context entry would name
/// the function's owner, the table's process, and that process's IOMMU table.
pub(super) proof fn update_pci_entry_eof_released_function_detached(pre: KernelK, root: RwLockPageTableRoot, f: PciBdf)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains(f),
        pre.prc_mp.spec_index(pre.pt_mp.spec_index(root).view().higher.prc_ptr).view().it_ptr is None,
    ensures
        pre.irt.view().spec_index_iommu_root(f.0, f.1, f.2) is None,
{
    pci_function_ownership_wf_pagetable_at(pre.irt.view(), pre.prc_mp, pre.pt_mp, root, f);
    assert(pre.irt.view().spec_index_iommu_root(f.0, f.1, f.2) is None) by { reveal(process_iommu_root_table_wf); };
}

/// EOF closure of `KernelK::update_pci_entry` for the root-table invariants: a claimed function was unowned, hence detached, and
/// a released one is detached, so no context entry or B/D/F of a DID changes its owner; the owner and the array of the updated
/// function move together.
proof fn update_pci_entry_eof_root_table(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        update_pci_entry_eof_owner_update(pre, post, root, index, update),
        post.irt.inv(),
        update matches PciEntryUpdate::Claim { bus, device, function } ==> pre.irt.view().spec_index_owner(bus, device, function) is None,
        update is Release ==> {
            let bdf = pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).bdf;
            &&& pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used
            &&& pre.irt.view().spec_index_iommu_root(bdf.0, bdf.1, bdf.2) is None
        },
    ensures
        process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
        iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
{
    broadcast use PciFunctionArray::wf_function_at, PciFunctionArray::wf_entry_at;
    reveal(update_pci_entry_eof_transition_framing);
    reveal(update_pci_entry_eof_owner_update);
    pagetable_objects_wf_at(pre.pt_mp, root);
    process_pagetable_wf_pagetable_at(pre.prc_mp, pre.pt_mp, root);
    match update {
        PciEntryUpdate::Claim { bus, device, function } => {
            assert(pre.irt.view().spec_index_iommu_root(bus, device, function) is None) by { reveal(process_iommu_root_table_wf); };
        },
        PciEntryUpdate::Release => {
            let bdf = pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).bdf;
            pre.pt_mp.spec_index(root).view().higher.pci.wf_entry_at(index);
            pci_function_ownership_wf_pagetable_at(pre.irt.view(), pre.prc_mp, pre.pt_mp, root, bdf);
        },
    }
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(update_pci_entry_eof_transition_framing); reveal(pci_function_ownership_wf); reveal(process_pagetable_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); };
}

/// EOF closure of `KernelK::update_pci_entry`: every kernel invariant holds after the update.
pub(super) proof fn update_pci_entry_eof(pre: KernelK, post: KernelK, root: RwLockPageTableRoot, index: int, update: PciEntryUpdate)
    requires
        pre.inv(),
        pre.pt_mp.dom().contains(root),
        0 <= index < PCI_FUNCTIONS_PER_PROCESS,
        pre.pt_mp.spec_index(root).locking_thread() is Write,
        post.pt_mp.perms_wf(),
        update_pci_entry_eof_transition_framing(pre, post, root, index, update),
        post.pt_mp.spec_index(root).view().higher.pci.wf(),
        post.irt.inv(),
        update_pci_entry_eof_owner_update(pre, post, root, index, update),
        update is Claim ==> {
            let process = pre.prc_mp.spec_index(pre.pt_mp.spec_index(root).view().higher.prc_ptr).view();
            &&& !(process.state.view() is TablesEmptied)
            &&& !(process.state.view() is Zombie)
        },
        update matches PciEntryUpdate::Claim { bus, device, function } ==> pre.irt.view().spec_index_owner(bus, device, function) is None,
        update matches PciEntryUpdate::Claim { bus, device, function } ==> !pre.pt_mp.spec_index(root).view().higher.pci.view().dom().contains((bus, device, function)),
        update is Release ==> {
            let bdf = pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).bdf;
            &&& pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).used
            &&& pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
                || whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_4k().dom() == Set::<VAddr>::empty()
                && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).mapping_2m().dom() == Set::<VAddr>::empty()
            &&& pre.irt.view().spec_index_iommu_root(bdf.0, bdf.1, bdf.2) is None
        },
        update is Release ==> pre.pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        update is Release ==> (forall|l4i: L4Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).spec_resolve_mapping_l4(l4i) is None)
            || pre.pt_mp.spec_index(root).view().higher.pci.spec_entry(index).count == 0
            && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.hidden_l1_tables_in_locked_windows()
            && forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i)]
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_tables.dom().contains(p) && pei_valid(i)
                    ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root).lower.l2_locking_thread(p, i) is None,
    ensures
        post.inv(),
{
    update_pci_entry_eof_page_tables(pre, post, root, index, update);
    update_pci_entry_eof_root_table(pre, post, root, index, update);
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by {
        reveal(update_pci_entry_eof_transition_framing); reveal(update_pci_entry_eof_owner_update); reveal(iommu_structure_cache_wf);
    };
    reveal(update_pci_entry_eof_transition_framing);
    reveal(update_pci_entry_eof_owner_update);
    process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post);
}

/// EOL closure of the `KernelK::release_pci_functions` loop for the root-table owners: releasing `g` after the functions
/// `done` leaves the owners with `done` and `g` released.
pub(super) proof fn release_pci_functions_eol_owners(
    old_owners: PerBdf<Option<RwLockProcessPtr>>, cur: PerBdf<Option<RwLockProcessPtr>>, new: PerBdf<Option<RwLockProcessPtr>>, done: Set<PciBdf>, g: PciBdf,
)
    requires
        pci_bdf_valid(g.0, g.1, g.2),
        done == Set::<PciBdf>::empty() ==> cur == old_owners,
        done != Set::<PciBdf>::empty() ==> cur == pci_owners_after_release(old_owners, done),
        new == per_bdf_update(cur, g.0 as int, g.1 as int, g.2 as int, None),
    ensures
        new == pci_owners_after_release(old_owners, done.insert(g)),
{
    let target = pci_owners_after_release(old_owners, done.insert(g));
    assert_seqs_equal!(new == target, b => {
        assert_seqs_equal!(new[b] == target[b], d => {
            assert_seqs_equal!(new[b][d] == target[b][d], f => {});
        });
    });
}
} // verus!
