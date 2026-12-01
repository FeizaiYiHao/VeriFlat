use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

verus! {
/// Closes `inv()` after `wlock_iommu_table`: only the table's lock state moved, and the IOTLB present-leaf clause does
/// not constrain a write-locked table.
pub(super) proof fn wlock_iommu_table_eof(pre: KernelK, post: KernelK, pre_lctx: LocalContext, iommu_table_ptr: RwLockPageTableRoot)
    requires
        pre.inv(),
        pre.it_mp.dom().contains(iommu_table_ptr),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        post == (KernelK { it_mp: post.it_mp, ..pre }),
        post.it_mp.perms_wf(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).inv(),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
        post.it_mp.spec_index(iommu_table_ptr).view_rodata() == pre.it_mp.spec_index(iommu_table_ptr).view_rodata(),
        post.it_mp.spec_index(iommu_table_ptr).view_ghost() == pre.it_mp.spec_index(iommu_table_ptr).view_ghost(),
        post.it_mp.spec_index(iommu_table_ptr).being_killed() == pre.it_mp.spec_index(iommu_table_ptr).being_killed(),
        post.it_mp.spec_index(iommu_table_ptr).killer_info() == pre.it_mp.spec_index(iommu_table_ptr).killer_info(),
        !pre.it_mp.spec_index(iommu_table_ptr).locked(),
        post.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
        post.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_thread_id == pre_lctx.thread_id(),
    ensures
        other_threads_holdings_kept(pre, post, pre_lctx.thread_id()),
        post.inv(),
        post.it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
{
    assert(post.it_mp.spec_index(iommu_table_ptr).view().leaves_present()) by { reveal(iommu_table_perms_wf); reveal(iommu_table_hidden_leaves_only_when_write_locked); };
    assert(iommu_table_perms_wf(post.it_mp)) by { reveal(iommu_table_perms_wf); reveal(iommu_table_hidden_leaves_only_when_write_locked); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
    assert(post.memory_management_inv()) by {
        process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post);
        iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); reveal(process_iommu_table_wf); reveal(page_iommu_table_wf);
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    };
    assert(iommu_root_table_process_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_root_table_process_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(iommu_root_table_process_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(other_threads_holdings_kept(pre, post, pre_lctx.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, pre_lctx.thread_id());
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
        iommu_table_perms_wf_implies_map_perms_wf(pre.it_mp);
    };
}

/// Closes `inv()` after `wunlock_iommu_table`: the released table's leaves are present, so its attached domains, which
/// cache a subset of them, cache only present leaves.
pub(super) proof fn wunlock_iommu_table_eof(pre: KernelK, post: KernelK, iommu_table_ptr: RwLockPageTableRoot)
    requires
        pre.inv(),
        pre.it_mp.dom().contains(iommu_table_ptr),
        pre.it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        post == (KernelK { it_mp: post.it_mp, ..pre }),
        post.it_mp.perms_wf(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        wunlock_ensures(pre.it_mp.spec_index(iommu_table_ptr), post.it_mp.spec_index(iommu_table_ptr)),
        pre.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
    ensures
        other_threads_holdings_kept(pre, post, pre.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_thread_id),
        post.inv(),
{
    assert(iommu_table_perms_wf(post.it_mp)) by { reveal(iommu_table_perms_wf); reveal(iommu_table_hidden_leaves_only_when_write_locked); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
    assert(post.memory_management_inv()) by {
        process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post);
        iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); reveal(process_iommu_table_wf); reveal(page_iommu_table_wf);
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    };
    assert(iommu_root_table_process_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_root_table_process_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(iommu_root_table_process_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(other_threads_holdings_kept(pre, post, pre.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_thread_id)) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, pre.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_thread_id);
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
        iommu_table_perms_wf_implies_map_perms_wf(pre.it_mp);
    };
}

/// Closes `inv()` after an IOMMU root-table write lock or unlock: only the root table's lock state moved.
pub(super) proof fn iommu_root_table_lock_op_eof(pre: KernelK, post: KernelK)
    requires
        pre.inv(),
        post == (KernelK { irt: post.irt, ..pre }),
        post.irt.inv(),
        post.irt.view() == pre.irt.view(),
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
}
} // verus!
