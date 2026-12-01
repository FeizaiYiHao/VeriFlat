//! Exact IOMMU payload calls with an actor-owned typed table writeback.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn iommu_raw_create_entry_l4_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, page_map_ptr: PageMapPtr,
    Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i) is None,
        page_ptr_valid(page_map_ptr),
        old(krnl).it_mp.spec_index(root).view().page_closure().contains(page_map_ptr) == false,
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize| #![trigger page_map_perm.value().spec_index(i)] pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.create_entry_l4(target_l4i, target_l3i, page_map_ptr, Tracked(page_map_perm), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_create_entry_l3_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l3_p: PageMapPtr,
    page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i) is None,
        page_ptr_valid(page_map_ptr),
        old(krnl).it_mp.spec_index(root).view().page_closure().contains(page_map_ptr) == false,
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize|
            #![trigger page_map_perm.value().spec_index(i).is_empty()]
            #![trigger page_map_perm.value().spec_index(i).perm.present]
            #![trigger page_map_perm.value().spec_index(i).perm.ps]
            #![trigger page_map_perm.value().spec_index(i).perm.kernel_present]
            pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.create_entry_l3(target_l4i, target_l3i, target_l2i, target_l3_p, page_map_ptr, Tracked(page_map_perm), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_create_entry_l2_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l2_p: PageMapPtr,
    page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr == target_l2_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is None,
        page_ptr_valid(page_map_ptr),
        old(krnl).it_mp.spec_index(root).view().page_closure().contains(page_map_ptr) == false,
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().iommu_wf(),
        forall|i: usize|
            #![trigger page_map_perm.value().spec_index(i).is_empty()]
            #![trigger page_map_perm.value().spec_index(i).perm.present]
            #![trigger page_map_perm.value().spec_index(i).perm.ps]
            #![trigger page_map_perm.value().spec_index(i).perm.kernel_present]
            pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.create_entry_l2(target_l4i, target_l3i, target_l2i, target_l2_p, page_map_ptr, Tracked(page_map_perm), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_map_4k_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr,
    target_entry: &MapEntry,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        pei_valid(target_l1i),
        iova_4k_valid(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i,))),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_4k_l1(target_l4i,target_l3i,target_l2i,target_l1i) is None
            || old(krnl).it_mp.spec_index(root).view().mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) == false,
        page_ptr_valid(target_entry.addr),
        !target_entry.is_io,
        target_entry.present,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.map_4k_page(target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, target_entry, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_unmap_4k_page_user_view_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        pei_valid(target_l1i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) is Some || old(krnl).it_mp.spec_index(root).view().mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) == true,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.unmap_4k_page_user_view(target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_unmap_4k_page_kernel_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        pei_valid(target_l1i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
        ({
            let table = old(krnl).it_mp.spec_index(root).view();
            let va = spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i));
            &&& table.mapping_4k().dom().contains(va)
            &&& !table.mapping_4k().spec_index(va).present || table.did is None
        }),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    table.unmap_4k_page_kernel(target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn iommu_raw_remove_l2_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l2_p: PageMapPtr,
    target_l1_p: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        pei_valid(target_l2i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr == target_l2_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i).unwrap().addr == target_l1_p,
        forall|i: L1Index| #![auto] pei_valid(i) ==> old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, i) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    let ret = table.remove_l2_entry(target_l4i, target_l3i, target_l2i, target_l2_p, target_l1_p, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}

pub fn iommu_raw_remove_l3_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3i: L3Index, target_l3_p: PageMapPtr, target_l2_p: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        pei_valid(target_l3i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, target_l3i).unwrap().addr == target_l2_p,
        forall|i: L2Index| #![auto] pei_valid(i) ==> old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l2(target_l4i, target_l3i, i) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    let ret = table.remove_l3_entry(target_l4i, target_l3i, target_l3_p, target_l2_p, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}

pub fn iommu_raw_remove_l4_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot,
    target_l4i: L4Index, target_l3_p: PageMapPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.dom().contains(root),
        old(krnl).it_mp.spec_index(root).is_init(),
        old(krnl).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), root, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(krnl).it_mp.spec_index(root).view().wf(),
        pei_valid(target_l4i),
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i) is Some,
        old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
        forall|i: L3Index| #![auto] pei_valid(i) ==> old(krnl).it_mp.spec_index(root).view().spec_resolve_mapping_l3(target_l4i, i) is None,
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let table = krnl.it_mp.borrow_mut_typed(root, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), lock_perm);
    let ret = table.remove_l4_entry(target_l4i, target_l3_p, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}

} // verus!
