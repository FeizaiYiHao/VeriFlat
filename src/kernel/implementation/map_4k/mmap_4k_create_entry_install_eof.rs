use vstd::prelude::*;
use crate::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;

verus! {
/// Retypes the staged page `pg_ptr` into a page-table page of `pagetable_ptr`, adds it to the table's page closure,
/// and charges it to `quota_thrd_ptr`; every entry the table held stays, the stale records stay, and every other kernel
/// field is unchanged.
#[verifier::opaque]
pub(super) open spec fn install_staged_4k_page_table_page_eof_transition_framing(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let old_pt = pre.pt_mp.spec_index(pagetable_ptr);
    let new_pt = post.pt_mp.spec_index(pagetable_ptr);
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr);
    let old_page = pre.pg_arr.spec_index(pg_idx).view();
    let new_page = post.pg_arr.spec_index(pg_idx).view();
    let old_thread = pre.thrd_mp.spec_index(quota_thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(quota_thrd_ptr);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr)
    &&& forall|r: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(r)] pre.pt_mp.dom().contains(r) ==> {
        &&& post.pt_mp.spec_index(r).view().higher.prc_ptr == pre.pt_mp.spec_index(r).view().higher.prc_ptr
        &&& post.pt_mp.spec_index(r).view().higher.pci == pre.pt_mp.spec_index(r).view().higher.pci
    }
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr))
    &&& forall|other_pagetable: RwLockPageTableRoot|
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), other_pagetable)]
        pre.pt_mp.dom().contains(other_pagetable) && other_pagetable != pagetable_ptr ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), other_pagetable) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), other_pagetable)
    &&& new_pt.locking_thread() == old_pt.locking_thread()
    &&& new_pt.being_killed() == old_pt.being_killed()
    &&& old_pt.locking_thread() is Write ==> new_pt.view().lower_backup.view() == post.pt_lower.view().spec_index(pagetable_ptr)
    &&& !(old_pt.locking_thread() is Write) ==> new_pt.view() == old_pt.view()
    &&& new_c.page_closure() == old_c.page_closure().insert(pg_ptr)
    &&& new_c.mapping_4k() == old_c.mapping_4k()
    &&& new_c.mapping_2m() == old_c.mapping_2m()
    &&& new_c.mapping_1g() == old_c.mapping_1g()
    &&& new_c.lower.window_stale_cpus == old_c.lower.window_stale_cpus
    &&& new_c.higher.table_stale_cpus == old_c.higher.table_stale_cpus
    &&& forall|l4i: L4Index| #![trigger new_c.spec_nonempty_l4(l4i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && old_c.spec_nonempty_l4(l4i) is Some ==> new_c.spec_nonempty_l4(l4i) == old_c.spec_nonempty_l4(l4i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_nonempty_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && old_c.spec_nonempty_l3(l4i, l3i) is Some ==> new_c.spec_nonempty_l3(l4i, l3i) == old_c.spec_nonempty_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_nonempty_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && old_c.spec_nonempty_l2(l4i, l3i, l2i) is Some
            ==> new_c.spec_nonempty_l2(l4i, l3i, l2i) == old_c.spec_nonempty_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == old_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) == old_c.spec_nonempty_2m_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_nonempty_1g_l3(l4i, l3i)] #![trigger old_c.spec_nonempty_1g_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> new_c.spec_nonempty_1g_l3(l4i, l3i) == old_c.spec_nonempty_1g_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_resolve_mapping_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && old_c.window_exists(l4i, l3i) ==> new_c.spec_resolve_mapping_l3(l4i, l3i) == old_c.spec_resolve_mapping_l3(l4i, l3i)
    &&& new_pt.view().higher.kernel_entries == old_pt.view().higher.kernel_entries
    &&& new_pt.view().higher.kernel_l4_end == old_pt.view().higher.kernel_l4_end
    &&& new_pt.view().higher.pcid == old_pt.view().higher.pcid
    &&& new_pt.view().higher.cr3 == old_pt.view().higher.cr3
    &&& new_pt.view().higher.prc_ptr == old_pt.view().higher.prc_ptr
    &&& new_pt.view().higher.pci == old_pt.view().higher.pci
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& new_page.is_init()
    &&& new_page.locking_thread() == old_page.locking_thread()
    &&& new_page.being_killed() == old_page.being_killed()
    &&& new_page.view_rodata() == old_page.view_rodata()
    &&& new_page.view_ghost() == old_page.view_ghost()
    &&& new_page.view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: pagetable_ptr, table_type: PT_TYPE } })
    &&& new_page.view().perm_4k.view() is None
    &&& new_page.view().addr == old_page.view().addr
    &&& new_page.view().ref_count == old_page.view().ref_count
    &&& new_page.view().owning_ctn == old_page.view().owning_ctn
    &&& new_page.view().mappings.view() == old_page.view().mappings.view()
    &&& new_page.view().iommu_mappings.view() == old_page.view().iommu_mappings.view()
    &&& new_page.view().free_list_node_storage == old_page.view().free_list_node_storage
    &&& new_page.view().free_list == old_page.view().free_list
    &&& new_page.view().perm_2m.view() == old_page.view().perm_2m.view()
    &&& new_page.view().perm_1g.view() == old_page.view().perm_1g.view()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, quota_thrd_ptr)
    &&& new_thread.is_init()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.view() == (Thread {
        quota_4k: new_thread.view().quota_4k, temp_allc_cache_4k: new_thread.view().temp_allc_cache_4k, syscall_progress: new_thread.view().syscall_progress, ..old_thread.view()
    })
    &&& new_thread.view().temp_allc_cache_4k.view() == old_thread.view().temp_allc_cache_4k.view().remove(pg_ptr)
    &&& new_thread.view().quota_4k == old_thread.view().quota_4k - 1
    &&& new_thread.view().syscall_progress.view() == mmap_4k_progress_after_directory(old_thread.view().syscall_progress.view(), level)
}

proof fn install_staged_4k_page_table_page_eof_subsystems_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread() is Write,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(quota_thrd_ptr).locking_thread() is Write,
    ensures post.subsystems_inv(),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp)) by { reveal(pagetable_table_stale_cpus_only_when_wlocked); };
    assert(page_array_wf(post.pg_arr)) by { reveal(page_array_wf); reveal(Page::mappings_va_valid); };
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked);
        reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
}

/// The new table page is not a mapped page, so every 4K page mapping relation closes as before.
proof fn install_staged_4k_page_table_page_eof_page_mappings_4k(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    pre.default_pagetable_wf_at(pagetable_ptr); reveal(pagetable_lower_wf); reveal(pagetable_objects_wf);
    broadcast use spec_va_4k_valid_index_roundtrip; reveal(mapped_4k_page_pagetable_wf);
}

/// The new table page is not a mapped page, so every 2M page mapping relation closes as before.
proof fn install_staged_4k_page_table_page_eof_page_mappings_2m(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    pre.default_pagetable_wf_at(pagetable_ptr); reveal(pagetable_lower_wf); reveal(pagetable_objects_wf);
    broadcast use spec_va_2m_valid_index_roundtrip; reveal(mapped_2m_page_pagetable_wf);
}

/// The new table page is not a mapped page, so every 1G page mapping relation closes as before.
proof fn install_staged_4k_page_table_page_eof_page_mappings_1g(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    broadcast use spec_va_1g_valid_index_roundtrip;
    reveal(pagetable_lower_wf); reveal(mapped_1g_page_pagetable_wf);
}

/// The table roots and their pages agree after the new table page is installed.
proof fn install_staged_4k_page_table_page_eof_table_roots(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pagetable_pages_wf(pre.pt_mp, pre.pt_lower.view(), pre.pg_arr),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures
        pagetable_root_page_page2table_wf(post.pt_mp, post.pg_arr),
        pagetable_root_page_table2page_wf(post.pt_mp, post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    page_ptr_roundtrip(); page_ptr2page_index_injective();
    reveal(pagetable_pages_wf);
}

/// The new table page joins the table's page closure as a page-table page; every other closure page keeps its state.
proof fn install_staged_4k_page_table_page_eof_table_closures(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pagetable_pages_wf(pre.pt_mp, pre.pt_lower.view(), pre.pg_arr),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures
        pagetable_closure_page_page2table_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        pagetable_closure_page_table2page_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    page_ptr_roundtrip(); page_ptr2page_index_injective();
    reveal(pagetable_pages_wf);
}

/// EOF closure of `install_staged_4k_page_table_page`: the process, emptied-table and owner leaves.
proof fn install_staged_4k_page_table_page_eof_process_tables(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    page_ptr_roundtrip(); page_ptr2page_index_injective();
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_match_preserved_for_pagetable_fields_eq(post.prc_mp, pre.pt_mp, post.pt_mp); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        reveal(process_emptied_tables_wf); reveal(process_pagetable_wf); reveal(process_objects_wf);
    };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by {
        reveal(process_object_pages_owner_wf); reveal(process_pagetable_wf); reveal(process_objects_wf); reveal(pagetable_pages_wf);
    };
}

proof fn install_staged_4k_page_table_page_eof_pagetable_pages(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
    ensures
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    install_staged_4k_page_table_page_eof_process_tables(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    install_staged_4k_page_table_page_eof_page_mappings_4k(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_page_mappings_2m(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_page_mappings_1g(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        install_staged_4k_page_table_page_eof_table_roots(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
        install_staged_4k_page_table_page_eof_table_closures(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr); reveal(pagetable_pages_wf);
    };
}

/// The new table page and the charged thread leave every BAR record and leaf as it was.
proof fn install_staged_4k_page_table_page_eof_pagetable_pci_mappings_wf(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pagetable_pci_mappings_wf(pre.pci_bars.view(), pre.pt_mp, pre.pt_lower.view()),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
    ensures pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    reveal(pagetable_pci_mappings_wf); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
}

/// The receiving table keeps its higher-level entries unless it is write-locked, so it hides no new L4 or L3 entry.
proof fn install_staged_4k_page_table_page_eof_hidden_l4_l3_entries(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(pre.pt_mp, pre.prc_mp),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
    ensures pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied);
}

/// Only the staged page changes state, from Owned4k to a page-table page: neither state is free, mapped or an object page,
/// so every object-page, huge-page and free-list relation closes as before, and the unchanged maps keep theirs.
proof fn install_staged_4k_page_table_page_eof_object_pages(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr)),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        post.subsystems_inv(),
    ensures
        pci_bar_table_wf(post.pci_bars.view()),
        pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr),
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
        allocator_1g_cpu_caches_empty_wf(post.allc_1g_mp),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_nonmapped_page_change(post.ctn_mp, post.prc_mp, pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by { container_allocator_free_4k_page_wf_preserved_for_nonfree_page_change(post.allc_4k_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, pg_idx); };
}

/// The staged page leaves the thread's 4K cache as it becomes a page-table page; every other staged page and cache stays.
proof fn install_staged_4k_page_table_page_eof_staged_pages(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr)),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        post.subsystems_inv(),
    ensures thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    page_ptr2page_index_injective();
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_4k_pages_wf); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
}

/// The staged page stops being an Owned4k page and no object page changes, so every page keeps its owner relation.
proof fn install_staged_4k_page_table_page_eof_page_owners(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        page_object_owner_wf(pre.ctn_mp, pre.thrd_mp, pre.pg_arr),
        container_owned_pages_wf(pre.ctn_mp, pre.pg_arr),
        thread_staged_pages_wf(pre.thrd_mp, pre.pg_arr),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr)),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
    ensures page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf);
}

/// The thread trades one staged 4K page for one unit of 4K quota, so its effective quota and every quota sum stay.
proof fn install_staged_4k_page_table_page_eof_quota_sums(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        container_allocator_quota_sum_wf(pre.ctn_mp, pre.prc_mp, pre.thrd_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        container_thread_wf(pre.ctn_mp, pre.thrd_mp),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
    container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
    container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
}

proof fn install_staged_4k_page_table_page_eof_memory_management_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        post.subsystems_inv(),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
    ensures post.memory_management_inv(),
{
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    install_staged_4k_page_table_page_eof_pagetable_pci_mappings_wf(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_hidden_l4_l3_entries(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_object_pages(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_staged_pages(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_page_owners(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_quota_sums(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
}

proof fn install_staged_4k_page_table_page_eof_process_management_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by {
        thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp);
    };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_thread_process_management_fields(post.prc_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
}

/// Point form of the structure-cache closure at one `(cpu_id, pcid)`: an entry the cache keeps was held by the table before,
/// so the table still holds it, and it resolves afterwards exactly when it resolved before.
broadcast proof fn install_staged_4k_page_table_page_eof_structure_cache_at(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cpu_id: CpuId, pcid: Pcid,
)
    requires
        cpu_structure_cache_wf(pre.cpu_tlb, pre.pt_mp, pre.pt_lower.view(), pre.cpu_arr, pre.pcid_needflush),
        cpu_dirty_map_covers_nonempty_caches(pre.cpu_arr, pre.cpu_tlb),
        cpu_dirty_map_process_pcid_match(pre.prc_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        pagetable_objects_wf(pre.pt_mp),
        pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view()),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_objects_wf(post.pt_mp),
    ensures
        #![trigger post.cpu_tlb.structure_cache((cpu_id, pcid)), install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr)]
        index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && !post.cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
        && (!post.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
            let dirty_entry = post.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
            let table = whole_pagetable(post.pt_mp, post.pt_lower.view(), dirty_entry.unwrap().pt_ptr);
            &&& single_structure_cache_subset_of_whole_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), table)
            &&& single_structure_cache_present_or_stale(post.cpu_tlb.structure_cache((cpu_id, pcid)), table, cpu_id)
        },
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    if index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && !post.cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
        && (!post.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) {
        cpu_structure_cache_wf_at(pre.cpu_tlb, pre.pt_mp, pre.pt_lower.view(), pre.cpu_arr, pre.pcid_needflush, cpu_id, pcid); cpu_dirty_map_wf_nonempty_cache_at(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb, cpu_id, pcid);
        if post.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid).unwrap().pt_ptr == pagetable_ptr {
            install_staged_4k_page_table_page_eof_structure_cache_subset_at(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr, cpu_id, pcid);
            install_staged_4k_page_table_page_eof_structure_cache_present_roots_at(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr, cpu_id, pcid);
            install_staged_4k_page_table_page_eof_structure_cache_present_windows_at(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr, cpu_id, pcid);
        }
    }
}

/// EOF closure of `install_staged_4k_page_table_page` for the paging-structure cache of `(cpu_id, pcid)` when it is dirty for
/// the table that received the new page: the new page removes no non-empty walk entry, so every cached entry stays a table entry.
proof fn install_staged_4k_page_table_page_eof_structure_cache_subset_at(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cpu_id: CpuId, pcid: Pcid,
)
    requires
        pagetable_objects_wf(pre.pt_mp),
        pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view()),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.cpu_tlb.structure_cache((cpu_id, pcid)) == pre.cpu_tlb.structure_cache((cpu_id, pcid)),
        single_structure_cache_subset_of_whole_pagetable(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr)),
        single_structure_cache_present_or_stale(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr), cpu_id),
    ensures
        single_structure_cache_subset_of_whole_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr)),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable_ptr);
    broadcast use PageTableHigher::spec_resolve_mapping_l4_some_implies_spec_nonempty_l4_eq, PageTableHigher::spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq,
        WholePageTable::spec_resolve_mapping_l2_some_implies_spec_nonempty_l2_eq;
}

/// EOF closure of `install_staged_4k_page_table_page` for cached root and L3 entries of the receiving table: every one that no longer
/// resolves still did not, so the table record keeps listing the CPU.
proof fn install_staged_4k_page_table_page_eof_structure_cache_present_roots_at(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cpu_id: CpuId, pcid: Pcid,
)
    requires
        pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view()),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.cpu_tlb.structure_cache((cpu_id, pcid)) == pre.cpu_tlb.structure_cache((cpu_id, pcid)),
        single_structure_cache_subset_of_whole_pagetable(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr)),
        single_structure_cache_present_or_stale(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr), cpu_id),
    ensures
        forall|i: L4Index| #![trigger post.cpu_tlb.structure_cache((cpu_id, pcid)).l4_entries.spec_index(i)]
            post.cpu_tlb.structure_cache((cpu_id, pcid)).l4_entries.dom().contains(i) &&
                whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(i) is None ==>
                    whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).higher.table_stale_cpus.view().contains(cpu_id),
        forall|key: (L4Index, L3Index)| #![trigger post.cpu_tlb.structure_cache((cpu_id, pcid)).l3_entries.spec_index(key)]
            post.cpu_tlb.structure_cache((cpu_id, pcid)).l3_entries.dom().contains(key) &&
                whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(key.0, key.1) is None ==>
                    whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).higher.table_stale_cpus.view().contains(cpu_id),
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable_ptr);
    broadcast use PageTableHigher::spec_resolve_mapping_l4_some_implies_spec_nonempty_l4_eq, PageTableHigher::spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq;
}

/// EOF closure of `install_staged_4k_page_table_page` for cached L2 entries of the receiving table: every one that does not
/// resolve lies in a stale window or under a stale table, as before.
proof fn install_staged_4k_page_table_page_eof_structure_cache_present_windows_at(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cpu_id: CpuId, pcid: Pcid,
)
    requires
        pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view()),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        pre.pt_mp.dom().contains(pagetable_ptr),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.cpu_tlb.structure_cache((cpu_id, pcid)) == pre.cpu_tlb.structure_cache((cpu_id, pcid)),
        single_structure_cache_subset_of_whole_pagetable(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr)),
        single_structure_cache_present_or_stale(pre.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr), cpu_id),
    ensures
        forall|key: (L4Index, L3Index, L2Index)| #![trigger post.cpu_tlb.structure_cache((cpu_id, pcid)).l2_entries.spec_index(key)]
            post.cpu_tlb.structure_cache((cpu_id, pcid)).l2_entries.dom().contains(key) &&
                whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(key.0, key.1, key.2) is None ==>
            if whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(key.0, key.1) is Some {
                let stale_key = (whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).window_l2_page(key.0, key.1), key.2);
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains(stale_key)
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.spec_index(stale_key).contains(cpu_id)
            } else {
                whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).higher.table_stale_cpus.view().contains(cpu_id)
            },
{
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable_ptr);
    broadcast use PageTableHigher::spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq, WholePageTable::spec_resolve_mapping_l2_some_implies_spec_nonempty_l2_eq;
}
pub(super) proof fn install_staged_4k_page_table_page_eof(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_page_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(pre.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        pre.pt_mp.dom().contains(pagetable_ptr),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Write || post.pt_mp.spec_index(pagetable_ptr).locking_thread() is Read,
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread() is Write,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(quota_thrd_ptr).locking_thread() is Write,
    ensures post.inv(),
{
    install_staged_4k_page_table_page_eof_subsystems_inv(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_pagetable_pages(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_memory_management_inv(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr);
    install_staged_4k_page_table_page_eof_process_management_inv(pre, post, level, pg_ptr, quota_thrd_ptr, pagetable_ptr);
    reveal(install_staged_4k_page_table_page_eof_transition_framing);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable_ptr);
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip, PageTableHigher::spec_resolve_mapping_l4_some_implies_spec_nonempty_l4_eq,
            PageTableHigher::spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq, WholePageTable::spec_resolve_mapping_l2_some_implies_spec_nonempty_l2_eq,
            WholePageTable::spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq, WholePageTable::spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq;
        reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); reveal(cpu_tlb_wf);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
        reveal(cpu_structure_cache_wf); broadcast use install_staged_4k_page_table_page_eof_structure_cache_at;
    };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
}

/// An L3 install at `indices` keeps every non-empty L3 entry of a user root resolvable: a non-empty entry other than the new one names an
/// L2 page that the table held before, under the same path, so it resolved before and still does.
pub(super) proof fn install_staged_4k_page_table_page_eof_nonempty_l3_resolves(pre: KernelK, post: KernelK, pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), pg_ptr: PagePtr)
    requires
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).wf(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).wf(),
        post.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end == pre.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end,
        pre.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= indices.0 && pei_valid(indices.0) && pei_valid(indices.1),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == pg_ptr,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.l2_tables.dom() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.l2_tables.dom().insert(pg_ptr),
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i)]
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i) is Some
                ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i),
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(l4i, l3i)]
            pre.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && !(l4i == indices.0 && l3i == indices.1)
                ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(l4i, l3i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(l4i, l3i),
    ensures
        (forall|l4i: L4Index, l3i: L3Index| #![trigger pre.pt_mp.spec_index(pagetable_ptr).view().higher.spec_nonempty_l3(l4i, l3i)]
            pre.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && pre.pt_mp.spec_index(pagetable_ptr).view().higher.spec_nonempty_l3(l4i, l3i) is Some
                ==> pre.pt_mp.spec_index(pagetable_ptr).view().higher.spec_resolve_mapping_l3(l4i, l3i) is Some)
            ==> forall|l4i: L4Index, l3i: L3Index| #![trigger post.pt_mp.spec_index(pagetable_ptr).view().higher.spec_nonempty_l3(l4i, l3i)]
                post.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && post.pt_mp.spec_index(pagetable_ptr).view().higher.spec_nonempty_l3(l4i, l3i) is Some
                    ==> post.pt_mp.spec_index(pagetable_ptr).view().higher.spec_resolve_mapping_l3(l4i, l3i) is Some,
{
    broadcast use PageTableHigher::disjoint_l4_l3_implies_nonempty_l3_addr_unique_at, PageTableHigher::spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq;
    reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::tables_reachable_wf);
}
}
