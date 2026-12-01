//! Holding preservation at the actual PCI BAR map writeback.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn pagetable_map_update_pci_mapping_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pagetable_ptr: RwLockPageTableRoot, index: usize,
    Ghost(m): Ghost<PciBarMapping>, add: bool, Tracked(lctx): Tracked<&LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_typed_lock_map_aligned(old(krnl).pt_mp, old(krnl).pt_lower.view(), lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == lctx.thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        index < PCI_FUNCTIONS_PER_PROCESS,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.spec_entry(index as int).used,
        add ==> !old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.view()[old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.spec_entry(index as int).bdf].contains(m),
        add ==> old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.view()[old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.spec_entry(index as int).bdf].len() < usize::MAX,
        !add ==> old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.view()[old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.pci.spec_entry(index as int).bdf].contains(m),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    pagetable_map_update_pci_mapping(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow()), pagetable_ptr, index,
        Ghost(m), add, Tracked(lctx), Tracked(pagetable_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(pagetable_window_holders_hold_pagetable);
        reveal(iommu_table_tlb_entries_present);
        assert(table_roots_kept(section_start, *krnl, lctx.thread_id())) by {
            reveal(other_threads_holdings_kept);
        };
        assert(table_owners_and_windows_kept(section_start, *krnl, lctx.thread_id())) by {
            reveal(other_threads_holdings_kept);
        };
    };
}

}
