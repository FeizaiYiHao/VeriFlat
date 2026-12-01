//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn iommu_table_map_clear_4k_present_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l1_ptr: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(spec_index2va(indices)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_clear_4k_present(&mut krnl.it_mp, iommu_table_ptr, indices, target_l1_ptr, Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_set_did_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, did: Option<VtdDomainId>, Tracked(lctx): Tracked<&LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(lctx.iommu_table_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == lctx.thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        did matches Some(d) ==> vtd_domain_id_valid(d),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    iommu_table_map_set_did(&mut krnl.it_mp, iommu_table_ptr, did, Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_unmap_4k_kernel_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l1_ptr: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(spec_index2va(indices)),
        !old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().spec_index(spec_index2va(indices)).present || old(krnl).it_mp.spec_index(iommu_table_ptr).view().did is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_unmap_4k_kernel(&mut krnl.it_mp, iommu_table_ptr, indices, target_l1_ptr, Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_insert_4k_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l1_ptr: PageMapPtr, target_entry: &MapEntry, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        iova_4k_valid(spec_index2va(indices)),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_4k_l1(indices.0, indices.1, indices.2, indices.3) is None
            || !old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(spec_index2va(indices)),
        page_ptr_valid(target_entry.addr),
        !target_entry.is_io,
        target_entry.present,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_insert_4k(&mut krnl.it_mp, iommu_table_ptr, indices, target_l1_ptr, target_entry, Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_create_entry_l4_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index), page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is None,
        page_ptr_valid(page_map_ptr),
        !old(krnl).it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(page_map_ptr),
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize| #![trigger page_map_perm.value().spec_index(i)] pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_create_entry_l4(&mut krnl.it_mp, iommu_table_ptr, indices, page_map_ptr, Tracked(page_map_perm), Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_create_entry_l3_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l3_ptr: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0)->0.addr == target_l3_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is None,
        page_ptr_valid(page_map_ptr),
        !old(krnl).it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(page_map_ptr),
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize| #![trigger page_map_perm.value().spec_index(i)] pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_create_entry_l3(&mut krnl.it_mp, iommu_table_ptr, indices, target_l3_ptr, page_map_ptr, Tracked(page_map_perm), Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_create_entry_l2_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None,
        page_ptr_valid(page_map_ptr),
        !old(krnl).it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(page_map_ptr),
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize| #![trigger page_map_perm.value().spec_index(i)] pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    iommu_table_map_create_entry_l2(&mut krnl.it_mp, iommu_table_ptr, indices, target_l2_ptr, page_map_ptr, Tracked(page_map_perm), Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_table_map_remove_table_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    iommu_table_ptr: RwLockPageTableRoot, scan: StructureScan, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<vstd::simple_pptr::PointsTo<IommuPageMap>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        iommu_table_perms_wf(old(krnl).it_mp),
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        iommu_table_lock_perm.state() is WriteLock,
        iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().structure_scan_wf(scan),
        scan.spec_table_page() is Some,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = iommu_table_map_remove_table_page(&mut krnl.it_mp, iommu_table_ptr, scan, Tracked(lctx), Tracked(iommu_table_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        iommu_table_perms_wf_implies_map_perms_wf(old(krnl).it_mp);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}

/// Completes the actual root-table owner writeback under the actor's physical write lock.
pub fn root_table_claim_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
    bus: usize, device: usize, function: usize, Ghost(owner): Ghost<RwLockProcessPtr>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).irt.wlocked_by(lctx),
        old(krnl).irt.is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).irt.locking_thread()->Write_lock_id,
        old(krnl).irt.view().wf(),
        pci_bdf_valid(bus, device, function),
        old(krnl).irt.view().spec_index_owner(bus, device, function) is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.irt.borrow_mut(Tracked(lctx), lp).claim(bus, device, function, Ghost(owner));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn root_table_release_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
    bus: usize, device: usize, function: usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).irt.wlocked_by(lctx),
        old(krnl).irt.is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).irt.locking_thread()->Write_lock_id,
        old(krnl).irt.view().wf(),
        pci_bdf_valid(bus, device, function),
        old(krnl).irt.view().spec_index_iommu_root(bus, device, function) is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.irt.borrow_mut(Tracked(lctx), lp).release(bus, device, function);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

/// Calls the real root-table API. Its private context-word writer is covered as part of this call.
pub fn root_table_attach_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
    bus: usize, device: usize, function: usize, root: PageTableRoot, did: VtdDomainId,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).irt.wlocked_by(lctx),
        old(krnl).irt.is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).irt.locking_thread()->Write_lock_id,
        old(krnl).irt.view().wf(),
        pci_bdf_valid(bus, device, function),
        page_ptr_valid(root),
        vtd_domain_id_valid(did),
        old(krnl).irt.view().spec_index_iommu_root(bus, device, function) is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.irt.borrow_mut(Tracked(lctx), lp).attach(bus, device, function, root, did);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

/// Calls the real root-table API. Its private context-word writer is covered as part of this call.
pub fn root_table_detach_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
    bus: usize, device: usize, function: usize,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).irt.wlocked_by(lctx),
        old(krnl).irt.is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).irt.locking_thread()->Write_lock_id,
        old(krnl).irt.view().wf(),
        pci_bdf_valid(bus, device, function),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.irt.borrow_mut(Tracked(lctx), lp).detach(bus, device, function);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

}
